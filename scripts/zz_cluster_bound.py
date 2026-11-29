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

    def bar2(H, psi, inside):
        """Second-order (Kato-Temple) bar; returns None if its hypotheses fail."""
        out = ~inside
        u = psi[inside]; b = H[np.ix_(inside, out)] @ psi[out]
        m = u @ u
        C = H[np.ix_(inside, inside)]
        eta = u @ C @ u / m
        ev = np.linalg.eigvalsh(C)
        k = int(np.argmin(np.abs(ev - eta)))
        others = np.delete(ev, k)
        G = 0.999 * np.min(np.abs(others - eta)) if others.size else 1e9
        if b @ b > G ** 2 * m:
            return None
        return abs(u @ b) / m + (b @ b) / (G * m)

    def bar(H, psi, inside):
        out = ~inside
        res = np.abs(H[np.ix_(inside, out)] @ psi[out])
        eps = res.max() if res.size else 0.0
        m = np.sum(psi[inside] ** 2)
        return np.sqrt(inside.sum() * eps ** 2 / m)

    print(" D | r | pairs | median |ZZ| kHz | actual err kHz | 1st-order bar/|ZZ| (median) | 2nd-order bar/|ZZ| median | worst | applies")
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
                q = [bar2(H1, v1[:, ma], in1), bar2(H1, v1[:, mb], in1), bar2(H2, v2[:, mab], in2)]
                tot2 = sum(q) if all(x is not None for x in q) else np.nan
                rows.append((abs(zz), abs(zz - zc), tot, tot2))
            if not rows:
                continue
            R = np.array(rows) * 1e3
            r1 = R[:, 2] / R[:, 0]
            ok = ~np.isnan(R[:, 3])
            r2 = R[ok, 3] / R[ok, 0]
            m2 = f"{np.median(r2):.3g}" if r2.size else "-"
            w2 = f"{r2.max():.3g}" if r2.size else "-"
            print(f" {D} | {r} | {len(R):5d} | {np.median(R[:,0]):16.3g} | {np.median(R[:,1]):14.3g} | "
                  f"{np.median(r1):27.3g} | {m2:>25} | {w2:>6} | {ok.sum()}/{len(R)}")


if __name__ == "__main__":
    main()
