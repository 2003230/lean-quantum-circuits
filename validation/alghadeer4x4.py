"""Validate the certified ZZ tool against the measured 4x4 fixed-frequency transmon lattice of
Alghadeer et al. (arXiv:2512.18148; same device as arXiv:2505.22276).

Data (validation/data/, transcribed from the papers' tables and figure labels):
  * f01 and alpha of all 16 qubits (measured);
  * |ZZ| of all 24 nearest-neighbour (NN) pairs (measured, Ramsey);
  * J of the 24 NN pairs, DERIVED by the authors from the measured ZZ (so not independent);
  * J_SWAP for 5 NN pairs, measured independently (AC-Stark anticrossings);
  * Table 2 diagonal couplings (derived; qubit label mapping unverified).

Tests
  T1 (independent): J = J_SWAP on its 5 pairs, and the mean J_SWAP on the other 19 NN pairs.
     Predict ZZ on the 5 pairs that have an independently measured J.
  T2 (consistency): J = derived J on all NN pairs. Certificate vs exact model vs measurement for
     all 24 NN pairs, including the two near-resonant outliers.
  T3 (long range): model predictions at Manhattan distance 2 and 3, compared with the measured
     means (~4.8 kHz and ~2.7 kHz, conditional on detection above 1 kHz), without and with the
     Table 2 diagonal couplings.
"""
import csv
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from zzcert import Device, certify_pair, exact_zz  # noqa: E402

HERE = os.path.join(os.path.dirname(__file__), "data")


def read(name):
    with open(os.path.join(HERE, name), encoding="utf-8") as f:
        return list(csv.DictReader(line for line in f if not line.startswith("#")))


qubits = read("alghadeer4x4_qubits.csv")
nn = read("alghadeer4x4_nn_pairs.csv")
diag = [r for r in read("alghadeer4x4_diag_pairs.csv") if r["source"] == "B"]
pos = {int(q["qubit"]): (int(q["col"]), int(q["row"])) for q in qubits}


def device(J_nn: dict, diag_J: dict | None = None) -> Device:
    d = {"qubits": [{"id": f"Q{q['qubit']}", "freq_MHz": float(q["f01_MHz"]),
                     "anharm_MHz": float(q["alpha_MHz"])} for q in qubits],
         "couplings": [{"a": f"Q{a}", "b": f"Q{b}", "J_MHz": v} for (a, b), v in J_nn.items()],
         "edge_threshold_MHz": 0.2}
    if diag_J:
        d["couplings"] += [{"a": f"Q{a}", "b": f"Q{b}", "J_MHz": v} for (a, b), v in diag_J.items()]
    return Device.from_dict(d)


def manhattan(a, b):
    return abs(pos[a][0] - pos[b][0]) + abs(pos[a][1] - pos[b][1])


meas = {(int(r["qA"]), int(r["qB"])): float(r["ZZ_meas_kHz"]) for r in nn}
Jzz = {(int(r["qA"]), int(r["qB"])): float(r["J_from_ZZ_MHz"]) for r in nn}
Jsw = {(int(r["qA"]), int(r["qB"])): float(r["J_swap_MHz"]) for r in nn if r["J_swap_MHz"]}
R = 3  # cluster radius (the 4x4 chip is small, so the cluster is nearly the whole chip)


def run_pairs(dev, pairs, label):
    print(f"\n--- {label} ---")
    print(f"{'pair':>7} {'measured |ZZ|':>14} {'certified ZZ [low, high] kHz':>32} {'exact model':>12} {'contains meas?':>15}")
    hits = 0
    for a, b in pairs:
        ia, ib = dev.names.index(f"Q{a}"), dev.names.index(f"Q{b}")
        c = certify_pair(dev, ia, ib, R)
        ex = exact_zz(dev, ia, ib)
        lo, hi = c["zz_lower_kHz"], c["zz_upper_kHz"]
        m = meas[(a, b)]
        ok = (lo <= m <= hi) or (lo <= -m <= hi)
        hits += ok
        print(f"{a:>3}-{b:<3} {m:14.2f} {c['zz_cluster_kHz']:10.2f} [{lo:8.2f}, {hi:8.2f}] {ex:12.2f} {('yes' if ok else 'no'):>15}")
    print(f"measured value inside the certified model interval: {hits}/{len(pairs)}")


# T1
mean_sw = float(np.mean(list(Jsw.values())))
J1 = {k: Jsw.get(k, mean_sw) for k in meas}
run_pairs(device(J1), sorted(Jsw), f"T1 independent: J_SWAP on 5 pairs, mean J_SWAP = {mean_sw:.3f} MHz elsewhere")

# T2
run_pairs(device(Jzz), sorted(meas), "T2 consistency: derived J on all 24 NN pairs (circular for NN magnitudes)")

# T3
for label, dJ in (("no diagonal couplings", None),
                  ("with Table 2 'scaled' diagonal couplings (label mapping unverified)",
                   {(int(r["qA_s"]), int(r["qB_s"])): float(r["value2_MHz"]) for r in diag}),
                  ("with Table 2 'unscaled' diagonal couplings (label mapping unverified)",
                   {(int(r["qA_s"]), int(r["qB_s"])): float(r["value1_MHz"]) for r in diag})):
    dev = device(Jzz, dJ)
    print(f"\n--- T3 long range, derived NN J, {label} ---")
    for Dm, meas_mean in ((2, 4.8), (3, 2.7)):
        vals, ups = [], []
        for a in range(1, 17):
            for b in range(a + 1, 17):
                if manhattan(a, b) != Dm:
                    continue
                ia, ib = dev.names.index(f"Q{a}"), dev.names.index(f"Q{b}")
                c = certify_pair(dev, ia, ib, R)
                vals.append(abs(exact_zz(dev, ia, ib))); ups.append(c["abs_zz_upper_kHz"])
        vals = np.array(vals)
        det = vals[vals > 1.0]
        print(f"  distance {Dm}: {len(vals)} pairs | model mean |ZZ| {vals.mean():.3g} kHz | "
              f"pairs above 1 kHz: {len(det)} (mean {det.mean() if det.size else float('nan'):.3g}) | "
              f"certified |ZZ| upper bound (median) {np.median(ups):.3g} kHz | measured mean ~{meas_mean} kHz")
