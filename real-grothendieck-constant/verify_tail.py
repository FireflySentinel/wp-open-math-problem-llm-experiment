"""Replay the analytic enclosures in PROOF.md on two halves of every arc.

Argument: Du's upper-bound-exact directory at the revision in PROOF.md.
Requires python-flint. The source certificate and all its bounds are unchanged.
"""
import importlib.util
import json
from pathlib import Path
import sys


def bisect_arcs(tail):
    rows = tail["intervals"]
    if tail["panels"] != 2048 or [r["interval"] for r in rows] != list(range(2048)):
        raise ValueError("unexpected partition")
    children = [dict(row, interval=2*i+j) for i, row in enumerate(rows) for j in (0, 1)]
    return dict(tail, panels=len(children), intervals=children)


def replay(du, spec, phys, tail):
    refined = bisect_arcs(tail)
    print("Checking", refined["panels"], "subintervals against the original parent bounds.")
    du.verify_flint320_tail(spec, phys, refined, prec=320, workers=1)
    print("All 4096 subintervals passed.")


def main(base):
    loader = importlib.util.spec_from_file_location("verify_c10a", base / "verify_c10a.py")
    du = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(du)

    def read(name):
        return json.loads((base / "certificate" / (name + ".json")).read_text(encoding="utf-8"))

    replay(du, read("cert_exact"), read("c10a_v2_physical"), read("c10a_v2_tail"))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
