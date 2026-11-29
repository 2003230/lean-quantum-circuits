"""Compare the proved ZZ bound with exact ZZ and with the first-order EPR model
on a 4x4 transmon lattice with parameters taken from arXiv:2512.18148.

Model (units: MHz): Bose-Hubbard with up to 2 excitations,
  H = sum_i w_i n_i + (alpha/2) n_i(n_i - 1) + sum_<ij> J_ij (a_i^+ a_j + h.c.)
Exact ZZ:  zeta_ab = E(11_ab) - E(10) - E(01) + E(00), dressed states by max overlap.
EPR (first order in alpha): chi_ab = 2 alpha sum_j v_a(j)^2 v_b(j)^2 over single-excitation modes.
Proved bound (Lean: zz_graph_bound_longrange): |chi_ab| <= (sum_j |c_j|) s^(-2 dist(a,b)),
  with c_j = 2 alpha, valid when gamma(s) = max_k sum_{l!=k} |M_kl| s^dist(k,l) < delta.
"""
import itertools
import numpy as np

L = 4
N = L * L
ALPHA = -196.4
site = lambda r, c: r * L + c
pos = [(i // L, i % L) for i in range(N)]
dist = np.array([[abs(pos[i][0] - pos[j][0]) + abs(pos[i][1] - pos[j][1]) for j in range(N)]
                 for i in range(N)])


def couplings(rng):
    J = np.zeros((N, N))
    for i in range(N):
        for j in range(i + 1, N):
            if dist[i, j] == 1:
                J[i, j] = rng.uniform(0.40, 1.064)          # NN, measured range
            elif dist[i, j] == 2 and pos[i][0] != pos[j][0] and pos[i][1] != pos[j][1]:
                J[i, j] = rng.uniform(0.0017, 0.0968)       # diagonal NNN: ASSUMED range (not verified in the source text)
            J[j, i] = J[i, j]
    return J


def build_block(w, J, nexc):
    states = [s for s in itertools.product(range(3), repeat=N) if sum(s) == nexc]
    idx = {s: k for k, s in enumerate(states)}
    H = np.zeros((len(states), len(states)))
    for k, s in enumerate(states):
        H[k, k] = sum(w[i] * s[i] + ALPHA / 2 * s[i] * (s[i] - 1) for i in range(N))
        for i in range(N):
            for j in range(N):
                if i == j or J[i, j] == 0 or s[j] == 0 or s[i] == 2:
                    continue
                t = list(s); amp = np.sqrt(s[j]); t[j] -= 1; amp *= np.sqrt(t[i] + 1); t[i] += 1
                H[idx[tuple(t)], k] += J[i, j] * amp
    return states, idx, H


def analyse(w, J, label):
    s1, i1, H1 = build_block(w, J, 1)
    s2, i2, H2 = build_block(w, J, 2)
    e1, v1 = np.linalg.eigh(H1)
    e2, v2 = np.linalg.eigh(H2)
    one = lambda a: i1[tuple(1 if k == a else 0 for k in range(N))]
    two = lambda a, b: i2[tuple(1 if k in (a, b) else 0 for k in range(N))]
    # single-excitation modes labelled by their home site
    m1 = [int(np.argmax(np.abs(v1[one(a), :]))) for a in range(N)]
    E1 = [e1[m] for m in m1]
    modes = [v1[:, m] for m in m1]  # amplitude on site j = modes[a][one(j)]
    amp = np.array([[modes[a][one(j)] for j in range(N)] for a in range(N)])
    perm = [one(k) for k in range(N)]
    M = H1[np.ix_(perm, perm)]  # single-excitation matrix, reordered to the site basis
    res = {}
    for a, b in itertools.combinations(range(N), 2):
        col = np.abs(v2[two(a, b), :])
        m = int(np.argmax(col))
        zeta = e2[m] - E1[a] - E1[b]
        chi = 2 * ALPHA * np.sum(amp[a] ** 2 * amp[b] ** 2)
        # bound
        delta = min(min(abs(E1[a] - M[k, k]) for k in range(N) if k != a),
                    min(abs(E1[b] - M[k, k]) for k in range(N) if k != b))
        best = None
        for s in np.linspace(1.0, 50.0, 4901):
            gam = max(sum(abs(M[k, l]) * s ** dist[k, l] for l in range(N) if l != k)
                      for k in range(N))
            if gam < delta:
                bnd = 2 * abs(ALPHA) * N * s ** (-2 * dist[a, b])
                best = bnd if best is None else min(best, bnd)
        res[(a, b)] = (dist[a, b], zeta, chi, best, col[m] ** 2)
    print(f"\n=== {label} ===")
    print(" D | pairs | mean |exact ZZ| kHz | mean |EPR chi| kHz | bound kHz (median) | bound applies")
    for D in range(1, 7):
        rows = [r for r in res.values() if r[0] == D]
        if not rows:
            continue
        ex = np.mean([abs(r[1]) for r in rows]) * 1e3
        ep = np.mean([abs(r[2]) for r in rows]) * 1e3
        bs = [r[3] for r in rows if r[3] is not None]
        bmed = f"{np.median(bs) * 1e3:.3g}" if bs else "-"
        print(f" {D} | {len(rows):5d} | {ex:18.3g} | {ep:17.3g} | {bmed:>18} | {len(bs)}/{len(rows)}")
    viol = [(k, r) for k, r in res.items() if r[3] is not None and abs(r[1]) > r[3]]
    print("pairs where exact |ZZ| exceeds the bound:", len(viol))
    weak = sum(1 for r in res.values() if r[4] < 0.5)
    print("pairs with ambiguous dressed-state labelling (overlap < 0.5):", weak)


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    J = couplings(rng)
    # Scenario 1: chip-like two interleaved bands (checkerboard) 4.80 / 4.90 GHz, +-20 MHz spread
    w1 = np.array([(4800.0 if (r + c) % 2 == 0 else 4900.0) + rng.uniform(-20, 20)
                   for (r, c) in pos])
    analyse(w1, J, "Chip-like: two interleaved bands (frequencies reused)")
    # Scenario 2: every qubit at a distinct frequency, 16 MHz apart, spread over 250 MHz
    order = rng.permutation(N)
    w2 = np.array([4780.0 + 16.0 * order[i] for i in range(N)])
    analyse(w2, J, "All frequencies distinct (16 MHz spacing)")
    # Scenario 3: large detunings, dispersive regime |Delta| >> |alpha| is NOT realistic for
    # transmons; instead widen spacing to 60 MHz to see how the bound tightens
    w3 = np.array([4500.0 + 60.0 * order[i] for i in range(N)])
    analyse(w3, J, "All distinct, 60 MHz spacing")
