"""Does a path-sum formula reproduce the exact ZZ?

Candidate (leading order in J, exact in alpha and the detunings):
  J_eff(a,b) = sum over self-avoiding paths a=p0,p1,...,pL=b of
               prod_i J(p_{i-1},p_i) / prod_{0<i<L} (wbar - w_{p_i}),   wbar = (w_a + w_b)/2
  zeta_path  = 2 (alpha_a + alpha_b) J_eff^2 / ((Delta + alpha_a) (Delta - alpha_b)),  Delta = w_a - w_b
For L = 1 this is the standard two-transmon formula. We compare it with the exact ZZ of the
Bose-Hubbard model (up to two excitations) on the chip-like 4x4 lattice from zz_check.py.
"""
import itertools
import numpy as np
import zz_check as Z


def paths(a, b, J, maxlen):
    out = []
    def go(p):
        if len(p) - 1 > maxlen:
            return
        if p[-1] == b:
            out.append(list(p)); return
        for q in range(Z.N):
            if q not in p and J[p[-1], q] != 0:
                go(p + [q])
    go([a])
    return out


def j_eff(a, b, w, J, extra):
    D = Z.dist[a, b]
    wbar = (w[a] + w[b]) / 2
    tot = 0.0
    for p in paths(a, b, J, D + extra):
        num = np.prod([J[p[i - 1], p[i]] for i in range(1, len(p))])
        den = np.prod([wbar - w[p[i]] for i in range(1, len(p) - 1)]) if len(p) > 2 else 1.0
        tot += num / den
    return tot


def exact_zz(w, J):
    s1, i1, H1 = Z.build_block(w, J, 1)
    s2, i2, H2 = Z.build_block(w, J, 2)
    e1, v1 = np.linalg.eigh(H1); e2, v2 = np.linalg.eigh(H2)
    one = lambda a: i1[tuple(1 if k == a else 0 for k in range(Z.N))]
    two = lambda a, b: i2[tuple(1 if k in (a, b) else 0 for k in range(Z.N))]
    E1 = [e1[int(np.argmax(np.abs(v1[one(a), :])))] for a in range(Z.N)]
    out = {}
    for a, b in itertools.combinations(range(Z.N), 2):
        m = int(np.argmax(np.abs(v2[two(a, b), :])))
        out[(a, b)] = e2[m] - E1[a] - E1[b]
    return out


def compare(w, J, label, extra=2):
    ex = exact_zz(w, J)
    print(f"\n=== {label} ===")
    print(" D | pairs | median ratio path/exact | worst ratio (max of r, 1/r) | within 2x | within 10x")
    for D in range(1, 5):
        rs = []
        for (a, b), z in ex.items():
            if Z.dist[a, b] != D or abs(z) < 1e-9:
                continue
            Je = j_eff(a, b, w, J, extra)
            Dl = w[a] - w[b]
            zp = 2 * 2 * Z.ALPHA * Je ** 2 / ((Dl + Z.ALPHA) * (Dl - Z.ALPHA))
            rs.append(zp / z)
        if not rs:
            continue
        rs = np.array(rs)
        worst = np.max(np.maximum(np.abs(rs), 1 / np.abs(rs)))
        w2 = np.mean((np.abs(rs) <= 2) & (np.abs(rs) >= 0.5))
        w10 = np.mean((np.abs(rs) <= 10) & (np.abs(rs) >= 0.1))
        print(f" {D} | {len(rs):5d} | {np.median(rs):23.3g} | {worst:28.3g} | {w2:9.0%} | {w10:10.0%}")


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    J = Z.couplings(rng)
    w1 = np.array([(4800.0 if (r + c) % 2 == 0 else 4900.0) + rng.uniform(-20, 20)
                   for (r, c) in Z.pos])
    compare(w1, J, "Chip-like two bands")
    order = rng.permutation(Z.N)
    w2 = np.array([4780.0 + 16.0 * order[i] for i in range(Z.N)])
    compare(w2, J, "Distinct, 16 MHz spacing")


def compare_combined(w, J, label, extra=2):
    """zeta ~ exchange term (path formula, exact in alpha_a, alpha_b)
            + spectator term 2 sum_{j != a,b} alpha_j v_a(j)^2 v_b(j)^2 (exact single-excitation modes)."""
    ex = exact_zz(w, J)
    s1, i1, H1 = Z.build_block(w, J, 1)
    e1, v1 = np.linalg.eigh(H1)
    one = lambda a: i1[tuple(1 if k == a else 0 for k in range(Z.N))]
    amp = []
    for a in range(Z.N):
        m = int(np.argmax(np.abs(v1[one(a), :])))
        amp.append(np.array([v1[one(j), m] for j in range(Z.N)]))
    print(f"\n=== {label}: exchange + spectator ===")
    print(" D | pairs | median ratio | within 2x | within 10x | median share of spectator term")
    for D in range(1, 5):
        rs, sh = [], []
        for (a, b), z in ex.items():
            if Z.dist[a, b] != D or abs(z) < 1e-9:
                continue
            with np.errstate(all="ignore"):
                Je = j_eff(a, b, w, J, extra)
            if not np.isfinite(Je):
                continue
            Dl = w[a] - w[b]
            zx = 2 * 2 * Z.ALPHA * Je ** 2 / ((Dl + Z.ALPHA) * (Dl - Z.ALPHA))
            zs = 2 * Z.ALPHA * sum(amp[a][j] ** 2 * amp[b][j] ** 2 for j in range(Z.N) if j not in (a, b))
            rs.append((zx + zs) / z)
            sh.append(abs(zs) / (abs(zx) + abs(zs)))
        if not rs:
            continue
        rs = np.array(rs)
        w2 = np.mean((np.abs(rs) <= 2) & (np.abs(rs) >= 0.5))
        w10 = np.mean((np.abs(rs) <= 10) & (np.abs(rs) >= 0.1))
        print(f" {D} | {len(rs):5d} | {np.median(rs):12.3g} | {w2:9.0%} | {w10:10.0%} | {np.median(sh):.2f}")


if __name__ == "__main__":
    compare_combined(w1, J, "Chip-like two bands")
    compare_combined(w2, J, "Distinct, 16 MHz spacing")
