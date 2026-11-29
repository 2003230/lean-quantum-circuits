"""Command line: certified ZZ table for a device description.

    python -m zzcert device.json --radius 3 [--max-distance 3] [--w 0.5] [--csv out.csv] [--verify]

device.json:
{
  "qubits":    [{"id": "Q1", "freq_MHz": 4800.0, "anharm_MHz": -196.4}, ...],
  "couplings": [{"a": "Q1", "b": "Q2", "J_MHz": 0.62}, ...],
  "edge_threshold_MHz": 0.2        (optional; couplings at least this strong define graph hops)
}
"""
import argparse
import csv
import json
import sys

from .core import Device, certify_all, exact_zz


def main(argv=None):
    p = argparse.ArgumentParser(prog="zzcert", description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("device")
    p.add_argument("--radius", type=int, default=3)
    p.add_argument("--max-distance", type=int, default=None)
    p.add_argument("--w", type=float, default=0.5,
                   help="overlap threshold defining full-chip dressed states (default 0.5)")
    p.add_argument("--csv", default=None)
    p.add_argument("--verify", action="store_true",
                   help="also compute the full-chip exact ZZ (small devices only)")
    a = p.parse_args(argv)
    with open(a.device, encoding="utf-8") as f:
        dev = Device.from_dict(json.load(f))
    rows = certify_all(dev, a.radius, a.w, a.max_distance)
    if a.verify:
        for r in rows:
            ia, ib = dev.names.index(r["a"]), dev.names.index(r["b"])
            r["zz_exact_kHz"] = exact_zz(dev, ia, ib)
            r["certified"] = r["zz_lower_kHz"] - 1e-9 <= r["zz_exact_kHz"] <= r["zz_upper_kHz"] + 1e-9
    cols = list(rows[0].keys()) if rows else []
    if a.csv:
        with open(a.csv, "w", newline="", encoding="utf-8") as f:
            wr = csv.DictWriter(f, fieldnames=cols); wr.writeheader(); wr.writerows(rows)
    hdr = f"{'pair':>12} {'hops':>4} {'qubits':>6} {'ZZ cluster kHz':>15} {'+/- kHz':>10} {'|ZZ| <= kHz':>12}"
    if a.verify:
        hdr += f" {'exact kHz':>11} {'ok':>3}"
    print(hdr)
    for r in rows:
        line = (f"{r['a'] + '-' + r['b']:>12} {str(r['hop_distance']):>4} {r['cluster_qubits']:6d} "
                f"{r['zz_cluster_kHz']:15.4g} {r['error_bar_kHz']:10.3g} {r['abs_zz_upper_kHz']:12.3g}")
        if a.verify:
            line += f" {r['zz_exact_kHz']:11.4g} {('yes' if r['certified'] else 'NO'):>3}"
        print(line)
    return 0


if __name__ == "__main__":
    sys.exit(main())
