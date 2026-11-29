"""How tight is the proved error bar of `zz_cluster_error`?
For each pair (a, b) and cluster region R (radius r around the shortest-path core):
  Lambda1 = single-excitation states on R, Lambda2 = two-excitation states supported in R.
  eps = max_{x in Lambda} |sum_{y not in Lambda} H_xy psi_y|, m = |psi restricted to Lambda|^2,
  bar = sqrt(|Lambda| eps^2 / m), summed over E11, E10, E01.
Compare with the actual error |ZZ_full - ZZ_cluster| and with |ZZ| itself."""
import itertools
import numpy as np
import zz_check as Z
from zz_cluster import region, zz_on_cluster


def main():
    rng = np.random.default_rng(1)
    J = Z.couplings(rng)
    w = np.array([(4800.0 if (r + c) % 2 == 0 else 4900.0) + rng.uniform(-20, 20) for (r, c) in Z.pos])
    s1, i1, H1 = Z.build_block(w, J, 1)
    s2, i2, H2 = Z.build_block(w, J, 2)
    e1, v1 = np.linalg.eigh(H1); e2, v2 = np.linalg.eigh(H2)
    one = lambda a: i1[tuple(1 if k == a else 0 for k in range(Z.N))]
    two = lambda a, b: i2[tuple(1 if k in (a, b) else 0 for k in range(Z.N))]

    def bar(H, psi, inside):
        out = ~inside
        res = np.abs(H[np.ix_(inside, out)] @ psi[out])
        eps = res.max() if res.size else 0.0
        m = np.sum(psi[inside] ** 2)
        return np.sqrt(inside.sum() * eps ** 2 / m)

    print(" D | r | pairs | median |ZZ| kHz | median actual err kHz | median proved bar kHz | bar/|ZZ| median | bar/|ZZ| worst")
    for D in (1, 2, 3):
        for r in (1, 2):
            rows = []
            for a, b in itertools.combinations(range(Z.N), 2):
                if Z.dist[a, b] != D:
                    continue
                reg = region(a, b, r)
                if len(reg) > 9:
                    continue
                ma = int(np.argmax(np.abs(v1[one(a), :]))); mb = int(np.argmax(np.abs(v1[one(b), :])))
                mab = int(np.argmax(np.abs(v2[two(a, b), :])))
                zz = e2[mab] - e1[ma] - e1[mb]
                zc = zz_on_cluster(reg, a, b, w, J)
                in1 = np.array([all(st[k] == 0 for k in range(Z.N) if k not in reg) for st in s1])
                in2 = np.array([all(st[k] == 0 for k in range(Z.N) if k not in reg) for st in s2])
                tot = bar(H1, v1[:, ma], in1) + bar(H1, v1[:, mb], in1) + bar(H2, v2[:, mab], in2)
                rows.append((abs(zz), abs(zz - zc), tot))
            if not rows:
                continue
            R = np.array(rows) * 1e3
            ratio = R[:, 2] / R[:, 0]
            print(f" {D} | {r} | {len(R):5d} | {np.median(R[:,0]):16.3g} | {np.median(R[:,1]):21.3g} | "
                  f"{np.median(R[:,2]):21.3g} | {np.median(ratio):15.3g} | {ratio.max():.3g}")


if __name__ == "__main__":
    main()
