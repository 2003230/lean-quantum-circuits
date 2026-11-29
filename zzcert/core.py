"""Certified local ZZ computation (a priori), following the Lean theorem
`QuantumCircuits.Cluster.zz_apriori`.

Model: Bose-Hubbard / transmon Hamiltonian restricted to at most two excitations,
    H = sum_i w_i n_i + (alpha_i / 2) n_i (n_i - 1) + sum_{i<j} J_ij (a_i^+ a_j + h.c.)
(all in MHz; the frequencies are angular frequencies divided by 2 pi). ZZ_ab = E11 - E10 - E01 + E00
uses the dressed states of a and b.

For each pair we diagonalize only a cluster (sites within `radius` hops of the shortest paths
between a and b) and compute the local residuals
    rho = || (H - lambda) phi ||   (phi = cluster eigenvector extended by zero),
which only involve couplings from the cluster to its outside. The theorem gives
    |ZZ_full - ZZ_cluster| <= (rho_11 + rho_10 + rho_01) / sqrt(w)
where the full-chip dressed states are defined as eigenstates with overlap^2 >= w with the cluster
states. The bound holds for ANY choice of cluster; the radius only controls how tight it is.
"""
from __future__ import annotations

import itertools
from collections import deque
from dataclasses import dataclass

import numpy as np


@dataclass
class Device:
    names: list[str]
    freq: np.ndarray        # MHz
    anharm: np.ndarray      # MHz (negative for transmons)
    J: np.ndarray           # MHz, symmetric, zero diagonal
    edge_threshold: float   # couplings with |J| >= this define graph hops for cluster choice

    @property
    def n(self) -> int:
        return len(self.names)

    @classmethod
    def from_dict(cls, d: dict) -> "Device":
        names = [q["id"] for q in d["qubits"]]
        ix = {s: k for k, s in enumerate(names)}
        freq = np.array([float(q["freq_MHz"]) for q in d["qubits"]])
        anh = np.array([float(q["anharm_MHz"]) for q in d["qubits"]])
        J = np.zeros((len(names), len(names)))
        for c in d["couplings"]:
            i, j = ix[c["a"]], ix[c["b"]]
            if i == j:
                raise ValueError("self-coupling")
            J[i, j] = J[j, i] = float(c["J_MHz"])
        thr = d.get("edge_threshold_MHz")
        if thr is None:
            thr = 0.1 * np.max(np.abs(J)) if np.any(J) else 0.0
        return cls(names, freq, anh, J, float(thr))

    def hop_distance(self) -> np.ndarray:
        """Graph distance using couplings with |J| >= edge_threshold (for cluster choice only)."""
        adj = [np.nonzero(np.abs(self.J[i]) >= self.edge_threshold)[0] for i in range(self.n)]
        D = np.full((self.n, self.n), 10**9, dtype=int)
        for s in range(self.n):
            D[s, s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                for v in adj[u]:
                    if D[s, v] > D[s, u] + 1:
                        D[s, v] = D[s, u] + 1
                        q.append(v)
        return D


def _hops_two(dev: Device, state: tuple[int, int]):
    """Yield (new_state, amplitude * J) for one hop applied to a two-excitation state."""
    i, j = state
    occ = {i: 2} if i == j else {i: 1, j: 1}
    for l, nl in occ.items():
        for m in np.nonzero(dev.J[l])[0]:
            new = dict(occ)
            new[l] -= 1
            if new[l] == 0:
                del new[l]
            nm = new.get(m, 0)
            if nm >= 2:
                continue
            amp = np.sqrt(nl) * np.sqrt(nm + 1) * dev.J[m, l]
            new[m] = nm + 1
            s = sorted(k for k, c in new.items() for _ in range(c))
            yield (s[0], s[1]), amp


def _diag_two(dev: Device, state):
    i, j = state
    return dev.freq[i] + dev.freq[j] + (dev.anharm[i] if i == j else 0.0)


def _cluster_one(dev: Device, sites: list[int], home: int):
    S = sites
    C = np.diag(dev.freq[S]) + dev.J[np.ix_(S, S)]
    ev, V = np.linalg.eigh(C)
    k = int(np.argmax(np.abs(V[S.index(home), :])))
    phi = V[:, k]
    out = [y for y in range(dev.n) if y not in set(S)]
    rho = float(np.linalg.norm(dev.J[np.ix_(out, S)] @ phi)) if out else 0.0
    return float(ev[k]), rho, float(phi[S.index(home)] ** 2)


def _cluster_two(dev: Device, sites: list[int], a: int, b: int):
    S = sorted(sites)
    states = [(i, j) for ii, i in enumerate(S) for j in S[ii:]]
    idx = {s: k for k, s in enumerate(states)}
    H = np.zeros((len(states), len(states)))
    for k, s in enumerate(states):
        H[k, k] = _diag_two(dev, s)
        for t, amp in _hops_two(dev, s):
            if t in idx:
                H[idx[t], k] += amp
    ev, V = np.linalg.eigh(H)
    home = idx[tuple(sorted((a, b)))]
    k = int(np.argmax(np.abs(V[home, :])))
    phi = V[:, k]
    res: dict[tuple[int, int], float] = {}
    for kk, s in enumerate(states):
        if phi[kk] == 0.0:
            continue
        for t, amp in _hops_two(dev, s):
            if t not in idx:
                res[t] = res.get(t, 0.0) + amp * phi[kk]
    rho = float(np.sqrt(sum(v * v for v in res.values())))
    return float(ev[k]), rho, float(phi[home] ** 2), len(states)


def cluster_sites(D: np.ndarray, a: int, b: int, radius: int) -> list[int]:
    n = D.shape[0]
    if D[a, b] >= 10**9:
        core = [a, b]
    else:
        core = [k for k in range(n) if D[a, k] + D[k, b] == D[a, b]]
    return sorted(k for k in range(n) if min(D[k, c] for c in core) <= radius)


def certify_pair(dev: Device, a: int, b: int, radius: int, w: float = 0.5, D=None) -> dict:
    if not (0 < w <= 1):
        raise ValueError("w must be in (0, 1]")
    D = dev.hop_distance() if D is None else D
    sites = cluster_sites(D, a, b, radius)
    l10, r10, _ = _cluster_one(dev, sites, a)
    l01, r01, _ = _cluster_one(dev, sites, b)
    l11, r11, p11, dim2 = _cluster_two(dev, sites, a, b)
    zz = l11 - l10 - l01
    bar = (r11 + r10 + r01) / np.sqrt(w)
    return {
        "a": dev.names[a], "b": dev.names[b],
        "hop_distance": int(D[a, b]) if D[a, b] < 10**9 else None,
        "radius": radius, "cluster_qubits": len(sites), "cluster_two_exc_states": dim2,
        "zz_cluster_kHz": zz * 1e3,
        "error_bar_kHz": bar * 1e3,
        "zz_lower_kHz": (zz - bar) * 1e3, "zz_upper_kHz": (zz + bar) * 1e3,
        "abs_zz_upper_kHz": (abs(zz) + bar) * 1e3,
        "w": w,
    }


def exact_zz(dev: Device, a: int, b: int) -> float:
    """Full-chip ZZ by exact diagonalization (for checking; cost grows like n^2 x n^2)."""
    r1 = _cluster_one(dev, list(range(dev.n)), a)[0]
    r2 = _cluster_one(dev, list(range(dev.n)), b)[0]
    r3 = _cluster_two(dev, list(range(dev.n)), a, b)[0]
    return (r3 - r1 - r2) * 1e3


def certify_all(dev: Device, radius: int, w: float = 0.5, max_distance: int | None = None,
                pairs=None) -> list[dict]:
    D = dev.hop_distance()
    if pairs is None:
        pairs = [(a, b) for a, b in itertools.combinations(range(dev.n), 2)
                 if max_distance is None or D[a, b] <= max_distance]
    return [certify_pair(dev, a, b, radius, w, D) for a, b in pairs]
