"""A priori ZZ certificate (Lean: QuantumCircuits.Cluster.zz_apriori) on a 6x6 transmon chip.

For a qubit pair (a, b) and a cluster radius r:
  * diagonalize the cluster Hamiltonians only (one- and two-excitation states supported in the
    cluster) to get the cluster ZZ and cluster eigenvectors phi;
  * compute the local residual rho = sqrt(sum_{y outside} (sum_{x in cluster} H_yx phi_x)^2),
    which needs only couplings from the cluster to its outside;
  * the theorem gives |ZZ_full - ZZ_cluster| <= (rho11 + rho10 + rho01) / sqrt(w), with dressed
    states defined by overlap^2 >= w with the cluster states (we report w = 1/2).
The full 36-site exact ZZ is computed only to check the certificate.
Parameters follow arXiv:2512.18148 (alpha/2pi = -196.4 MHz, NN J/2pi in [0.401, 1.064] MHz,
two interleaved frequency bands near 4.8 and 4.9 GHz); diagonal NNN couplings are ASSUMED.
"""
import itertools
import numpy as np

ALPHA = -196.4  # MHz


def lattice(L, rng):
    N = L * L
    pos = [(i // L, i % L) for i in range(N)]
    dist = np.array([[abs(p[0] - q[0]) + abs(p[1] - q[1]) for q in pos] for p in pos])
    J = np.zeros((N, N))
    for i in range(N):
        for j in range(i + 1, N):
            if dist[i, j] == 1:
                J[i, j] = rng.uniform(0.401, 1.064)
            elif dist[i, j] == 2 and pos[i][0] != pos[j][0] and pos[i][1] != pos[j][1]:
                J[i, j] = rng.uniform(0.0017, 0.0968)
            J[j, i] = J[i, j]
    w = np.array([(4800.0 if (r + c) % 2 == 0 else 4900.0) + rng.uniform(-20, 20) for r, c in pos])
    return N, pos, dist, J, w


def hamiltonians(N, J, w):
    H1 = np.diag(w) + J
    states = [(i, j) for i in range(N) for j in range(i, N)]  # i == j: double occupancy
    idx = {s: k for k, s in enumerate(states)}
    H2 = np.zeros((len(states), len(states)))
    for k, (i, j) in enumerate(states):
        H2[k, k] = w[i] + w[j] + (ALPHA if i == j else 0.0)
        occ = {i: 2} if i == j else {i: 1, j: 1}
        for l, nl in occ.items():
            for m in np.nonzero(J[l])[0]:
                new = dict(occ); new[l] -= 1
                if new[l] == 0:
                    del new[l]
                nm = new.get(m, 0)
                if nm == 2:
                    continue
                amp = np.sqrt(nl) * np.sqrt(nm + 1)
                new[m] = nm + 1
                sites = sorted([s for s, c in new.items() for _ in range(c)])
                H2[idx[tuple(sites)], k] += J[m, l] * amp
    return H1, H2, states, idx


def cluster_state(H, inside, bare):
    """Cluster eigenvector (extended by zero) with max overlap with the bare state, and its
    eigenvalue and local residual."""
    ins = np.nonzero(inside)[0]
    C = H[np.ix_(ins, ins)]
    ev, V = np.linalg.eigh(C)
    pos_b = list(ins).index(bare)
    k = int(np.argmax(np.abs(V[pos_b, :])))
    phi = np.zeros(H.shape[0]); phi[ins] = V[:, k]
    out = np.nonzero(~inside)[0]
    rho = np.linalg.norm(H[np.ix_(out, ins)] @ V[:, k])
    return ev[k], phi, rho


def region(dist, a, b, r):
    N = dist.shape[0]
    core = [k for k in range(N) if dist[a, k] + dist[k, b] == dist[a, b]]
    return {k for k in range(N) if min(dist[k, c] for c in core) <= r}


def main():
    rng = np.random.default_rng(7)
    import sys
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    N, pos, dist, J, w = lattice(L, rng)
    H1, H2, states, idx = hamiltonians(N, J, w)
    e1, V1 = np.linalg.eigh(H1)
    e2, V2 = np.linalg.eigh(H2)
    m0 = 1 if L <= 6 else 3
    interior = [k for k in range(N) if m0 <= pos[k][0] <= L - 1 - m0 and m0 <= pos[k][1] <= L - 1 - m0]
    print(" D | r | pairs | cluster sites | median |ZZ| kHz | median actual err kHz | median a priori bar kHz (w=1/2) | bar/|ZZ| median | worst | bar valid | min overlap^2")
    for D in (1, 2, 3):
        pairs = [(a, b) for a, b in itertools.combinations(interior, 2) if dist[a, b] == D][:(12 if L <= 6 else 6)]
        for r in ((1, 2, 3) if L <= 6 else (2, 3, 4)):
            rows = []
            for a, b in pairs:
                reg = region(dist, a, b, r)
                in1 = np.array([k in reg for k in range(N)])
                in2 = np.array([i in reg and j in reg for (i, j) in states])
                l10, p10, r10 = cluster_state(H1, in1, a)
                l01, p01, r01 = cluster_state(H1, in1, b)
                l11, p11, r11 = cluster_state(H2, in2, idx[tuple(sorted((a, b)))])
                zz_cl = l11 - l10 - l01
                # full-chip dressed states: eigenvector with max overlap with the cluster state
                def full(e, V, phi):
                    ov = (V.T @ phi) ** 2
                    k = int(np.argmax(ov)); return e[k], ov[k]
                E10, o10 = full(e1, V1, p10); E01, o01 = full(e1, V1, p01); E11, o11 = full(e2, V2, p11)
                zz = E11 - E10 - E01
                bar = (r11 + r10 + r01) / np.sqrt(0.5)
                omin = min(o10, o01, o11)
                rows.append((abs(zz), abs(zz - zz_cl), bar, omin, len(reg)))
            if not rows:
                continue
            R = np.array(rows)
            zzk, errk, bark = R[:, 0] * 1e3, R[:, 1] * 1e3, R[:, 2] * 1e3
            valid = np.mean((R[:, 1] <= R[:, 2] + 1e-12))
            ratio = bark / zzk
            print(f" {D} | {r} | {len(R):5d} | {np.median(R[:,4]):13.0f} | {np.median(zzk):16.3g} | "
                  f"{np.median(errk):21.3g} | {np.median(bark):31.3g} | {np.median(ratio):15.3g} | "
                  f"{ratio.max():.3g} | {valid:9.0%} | {R[:,3].min():.3f}")


if __name__ == "__main__":
    main()
