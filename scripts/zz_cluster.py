"""Cluster truncation: compute ZZ_ab exactly on the sub-lattice of sites within graph distance r
of the shortest-path region between a and b, and compare with the full 16-site exact ZZ."""
import itertools
import numpy as np
import zz_check as Z
from zz_path import exact_zz


def zz_on_cluster(sites, a, b, w, J):
    S = sorted(sites); n = len(S); ia, ib = S.index(a), S.index(b)
    Js = J[np.ix_(S, S)]; ws = w[S]
    def block(nexc):
        st = [s for s in itertools.product(range(3), repeat=n) if sum(s) == nexc]
        idx = {s: k for k, s in enumerate(st)}
        H = np.zeros((len(st), len(st)))
        for k, s in enumerate(st):
            H[k, k] = sum(ws[i] * s[i] + Z.ALPHA / 2 * s[i] * (s[i] - 1) for i in range(n))
            for i in range(n):
                for j in range(n):
                    if i == j or Js[i, j] == 0 or s[j] == 0 or s[i] == 2:
                        continue
                    t = list(s); amp = np.sqrt(s[j]); t[j] -= 1; amp *= np.sqrt(t[i] + 1); t[i] += 1
                    H[idx[tuple(t)], k] += Js[i, j] * amp
        return idx, H
    i1, H1 = block(1); i2, H2 = block(2)
    e1, v1 = np.linalg.eigh(H1); e2, v2 = np.linalg.eigh(H2)
    one = lambda x: i1[tuple(1 if k == x else 0 for k in range(n))]
    E = lambda x: e1[int(np.argmax(np.abs(v1[one(x), :])))]
    m = int(np.argmax(np.abs(v2[i2[tuple(1 if k in (ia, ib) else 0 for k in range(n))], :])))
    return e2[m] - E(ia) - E(ib)


def region(a, b, r):
    core = [k for k in range(Z.N) if Z.dist[a, k] + Z.dist[k, b] == Z.dist[a, b]]
    return {k for k in range(Z.N) if min(Z.dist[k, c] for c in core) <= r}


def run(w, J, label):
    ex = exact_zz(w, J)
    print(f"\n=== {label} ===")
    print(" D | r | median sites | median |rel err| | worst |rel err|")
    for D in (1, 2, 3):
        for r in (0, 1):
            errs, sz = [], []
            for (a, b), z in ex.items():
                if Z.dist[a, b] != D or abs(z) < 1e-6:
                    continue
                reg = region(a, b, r)
                if len(reg) > 9:
                    continue
                zc = zz_on_cluster(reg, a, b, w, J)
                errs.append(abs(zc - z) / abs(z)); sz.append(len(reg))
            if errs:
                print(f" {D} | {r} | {np.median(sz):12.0f} | {np.median(errs):16.2%} | {np.max(errs):15.2%}  ({len(errs)} pairs)")


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    J = Z.couplings(rng)
    w1 = np.array([(4800.0 if (r + c) % 2 == 0 else 4900.0) + rng.uniform(-20, 20) for (r, c) in Z.pos])
    run(w1, J, "Chip-like two bands")
