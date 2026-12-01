"""Run the standard-library certificate checks under Python 3.10 or later."""

import json
from pathlib import Path
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parent
CHECKS = (
    ("Steiner S(2,4,n)", "wave17e_s2kn_exact_rational_cert", "part1_certify_all_s24n"),
    ("Steiner S(2,5,n), four small parameters", "wave21g_private_point_johnson_s25", "verify_small_s25n"),
    ("Disjoint-minimal sharpness", "wave19a_cosingleton_sharpness", "main"),
    ("Hypertree and girth certificates", "wave20b_verify_shot14_and_attack_frontiers", "verify_shot14_exact"),
    ("Size-dominance counterexamples", "wave21a_verify_trans_k3_and_explore_k4_delta2", "part1_verify_hand_cexs"),
    ("Five local height-6 models", "wave22a_verify_sol15", "main"),
    ("Abstract two-copoint counterexample", "wave22e_test_3plus3_and_car2_n8", "part1_test_3plus3"),
    ("Linear degree-four counterexample", "verify_delta4_counterexample", "part1_verify_astra12_cex"),
)


def verify_sat_records():
    shards = (
        ("wave11c_uncond_ji7_33to64.json", 33, 64),
        ("wave13e_uncond_ji8_47to64.json", 47, 64),
        ("wave13d_uncond_ji8_65to128.json", 65, 128),
    )
    for filename, first, last in shards:
        data = json.loads((ROOT / filename).read_text(encoding="utf-8"))
        rows = data if isinstance(data, list) else data["shards"]
        if sorted(row["size"] for row in rows) != list(range(first, last + 1)):
            raise ValueError(f"{filename}: missing or duplicate shard sizes")
        if any(row["status"] != "UNSAT" for row in rows):
            raise ValueError(f"{filename}: expected every recorded shard to be UNSAT")
    print("PASS  Archived SAT records (114 UNSAT entries, metadata only)", flush=True)


def main():
    for label, module, function in CHECKS:
        started = time.monotonic()
        try:
            result = subprocess.run(
                [sys.executable, "-E", "-B", "-S", "-X", "utf8", "-c",
                 f"from {module} import {function}; {function}()"],
                cwd=ROOT,
                timeout=15,
            )
        except subprocess.TimeoutExpired:
            raise SystemExit(f"FAIL  {label} (15-second timeout)") from None
        if result.returncode:
            raise SystemExit(f"FAIL  {label} (exit {result.returncode})")
        print(f"PASS  {label} ({time.monotonic() - started:.2f}s)", flush=True)
    verify_sat_records()
    print("ALL PASS (8 certificate checks and 1 SAT-record check)")


if __name__ == "__main__":
    main()
