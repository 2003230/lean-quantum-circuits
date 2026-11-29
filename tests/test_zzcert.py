"""The certified interval must contain the exact full-chip ZZ (run: python tests/test_zzcert.py)."""
import json, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from zzcert import Device, certify_all, exact_zz

dev = Device.from_dict(json.load(open(os.path.join(os.path.dirname(__file__), "..", "examples", "lattice_5x5.json"))))
bad = 0; tot = 0
for radius in (1, 2):
    for r in certify_all(dev, radius, max_distance=3):
        ex = exact_zz(dev, dev.names.index(r["a"]), dev.names.index(r["b"]))
        tot += 1
        if not (r["zz_lower_kHz"] - 1e-9 <= ex <= r["zz_upper_kHz"] + 1e-9):
            bad += 1; print("VIOLATION", r, ex)
print(f"{tot} certificates checked, {bad} violations")
sys.exit(1 if bad else 0)
