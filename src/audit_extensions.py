"""Audit only the named results of the two papers. Run on a Linux Lean host.
From the repository root: python3 src/audit_extensions.py
Requires elan and the pinned Lake dependencies. A nonzero exit means no pass.
"""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1] / "lean4"
MODULES = ["RadoNumbers.LastBlock", "RadoNumbers.OmittedPairs"]
DECLS = [
    "RadoNumbers.last_block_lift",
    "RadoNumbers.last_block_tower",
    "RadoNumbers.thm_lower",
    "RadoNumbers.mono_solution_characterization",
    "RadoNumbers.one_point_test",
    "RadoNumbers.upper_iff_blocks",
    "RadoNumbers.binary_dpp_fails",
    "RadoNumbers.omitted_block_iff_pair",
    "RadoNumbers.upper_implies_omitted_pairs",
    "RadoNumbers.keep_omission",
    "RadoNumbers.exact_iff_omitted_pairs",
    "RadoNumbers.dpl_pigeonhole",
    "RadoNumbers.dpl_class_bound",
    "RadoNumbers.dpl_implies_rado_upper",
    "RadoNumbers.multiples_subcoloring_valid",
    "RadoNumbers.relabel_omitted_color",
    "RadoNumbers.cascade_step",
    "RadoNumbers.cascade_compression_iff_upper_bound",
    "RadoNumbers.dpl_implies_isRadoNumber",
    "RadoNumbers.thm_cascade_matching",
    "RadoNumbers.cascade_compression_fails_of_breakdown",
]
ALLOW = {"propext", "Classical.choice", "Quot.sound"}

def check(report, names=DECLS):
    for name in names:
        pattern = (r"'" + re.escape(name) +
                   r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
        matches = list(re.finditer(pattern, report))
        if len(matches) != 1:
            raise ValueError(f"expected a single dependency report for {name}")
        raw = matches[0].group(1)
        found = {s.strip() for s in raw.split(",")} if raw is not None else set()
        if found - ALLOW:
            raise ValueError(f"{name}: unexpected dependencies {sorted(found-ALLOW)}")

def self_test():
    example = "'example' depends on axioms: [propext, Quot.sound]"
    check(example, ["example"])
    for s in ["", example*2, example.replace("propext", "sorryAx"),
              example.replace("Quot.sound", "RadoNumbers.unproved")]:
        try:
            check(s, ["example"])
        except ValueError:
            continue
        raise RuntimeError("dependency check failed to reject a control")

def main():
    self_test()
    subprocess.run(["lake","build",*MODULES],cwd=ROOT,check=True)
    query = "".join("import "+m+"\n" for m in MODULES)
    query += "".join("#check "+n+"\n#print axioms "+n+"\n" for n in DECLS)
    p = subprocess.run(["lake","env","lean","--trust=0","--stdin"],
                       input=query,cwd=ROOT,capture_output=True,text=True)
    print(p.stdout)
    if p.stderr:
        print(p.stderr)
    p.check_returncode()
    check(p.stdout)
    print("Accepted dependency reports:", len(DECLS))

if __name__=="__main__":
    main()
