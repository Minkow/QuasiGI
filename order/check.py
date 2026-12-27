#!/usr/bin/env python3
"""Rebuild the search with the order estimates in an isolated Lake package."""
import argparse
import difflib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
main_check = runpy.run_path(str(ROOT / "verify.py"))
audit = main_check["audit"]
check = main_check["check"]
env = main_check["env"].copy()
env["LAKE_NO_CACHE"] = "1"
env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
work = ROOT / ".lake" / "order"
imports = re.compile(r"^import ([\w.]+)$", re.MULTILINE)
prefixes = ("Quasigroup.", "Supplement.")

# One cost estimate replaces a permutation trichotomy in the 23
# frozen modules forwarding it to the soluble recursion and in the two
# supplemental position estimates. Only TerminalScanCounts extracts the
# estimate. All other edits are listed individually.
forwarders = """
AxisPlanOrder AxisPlanReceipt CallCostOrder DigitTraceComplete DigitTraceOrder
PositionScanAccount PositionScanAudit PositionScanBatch PositionScanBranch
PositionScanEstimate PositionScanPair PositionScanPriced PositionScanReserve
PositionScanRun PositionScanScale PositionScanTotal ResidualScanPrice
ResidualScanUse ShearBillOrder ShearPlanOrder TerminalScanCounts
TerminalScanLeafWork TerminalScanMeasured
""".split()
budget = ("Supplement.SimpleOrders.Kernel", [
    ("exact Carry.mass a law.permutation.price",
     "exact QIso.Supplement.SimpleOrders.carry a law.permutation", 1),
    ("law.outer law.permutation", "law.choices law.logSquare", 1),
])
slots = "(QIso.Supplement.OrbitLabels.Grid n k D.Index)"
changes = {
    "Quasigroup.KnownBoardWindow": ("Supplement.SimpleOrders.Kernel", [
        ("  permutation : PrimitiveSize.{u}\n  pair : PairGeneration.{u}\n  outer : Factors.Schreier.{u}",
         "  permutation : PrimitivePrice.{u}\n"
         "  logSquare : QIso.Supplement.SimpleOrders.LogSquare.{u}\n"
         "  automorphisms : QIso.Supplement.JointWeight.AutBound.{u} 16\n"
         "  choices : QIso.Supplement.JointWeight.Choices.{u} 20", 1),
    ]),
    "Quasigroup.KnownBoardAllocation": budget,
    "Quasigroup.PointCodePacket": budget,
    "Quasigroup.KnownBoardCut": ("Supplement.JointWeight.Restriction", [
        ("NormalGate.restriction law.pair",
         "QIso.Supplement.JointWeight.by_order law.automorphisms", 3),
        ("x * (2 + Real.logb 2 (2+x))", "x * (16 + Real.logb 2 (2+x))", 1),
        ("  (QIso.Supplement.JointWeight.by_order law.automorphisms D.matrices.ker).choose_spec.2",
         "  by simpa only [surcharge,Nat.cast_ofNat] using\n"
         "    (QIso.Supplement.JointWeight.by_order law.automorphisms D.matrices.ker).choose_spec.2", 1),
    ]),
    "Quasigroup.KnownBoardSurcharge": (None, [
        ("log_price : 2 + Real.logb", "log_price : 16 + Real.logb", 1),
    ]),
    "Quasigroup.FibreGateEngine": ("Supplement.OrbitLabels.Limit", [
        ("(Label D.Factor)", slots, 2),
        ("include p size t in\ntheorem small", "include p in\ntheorem small", 1),
        ("labels size t D p.w.core.big", "QIso.Supplement.OrbitLabels.small k D.Index p.w.core.big", 1),
        ("small p size t D", "small p D", 1),
    ]),
    "Quasigroup.FibreGateRounds": ("Supplement.OrbitLabels.Limit", [
        ("(Label D.Factor)", slots, 3),
        ("labels size t D big", "QIso.Supplement.OrbitLabels.small k D.Index big", 1),
    ]),
    "Quasigroup.FibreGatePrice": ("Supplement.OrbitLabels.Limit", [
        ("(Label D.Factor)", slots, 2),
    ]),
    "Quasigroup.FibreGateAnswer": ("Supplement.OrbitLabels.Limit", [
        ("let M := route (D.flat C.D) (FibreNode.nonab D) p.law.pair",
         "let M := QIso.Supplement.OrbitLabels.route D A", 1),
    ]),
}


for suffix in forwarders:
    rules = [("Factors.PrimitiveSize.{u}", "Factors.PrimitivePrice.{u}", 1)]
    if suffix == "TerminalScanCounts":
        rules.append(("size.price (Factors.PrimeBridge.linear", "size (Factors.PrimeBridge.linear", 1))
    changes["Quasigroup." + suffix] = (None, rules)

for name in ("Supplement.MixedDimension.Order", "Supplement.ShearRequests.Order"):
    changes[name] = (None, [("Factors.PrimitiveSize.{u}", "Factors.PrimitivePrice.{u}", 1)])


def relative(name):
    return Path(*name.split(".")).with_suffix(".lean")


def graph():
    """Keep the common prefix. Redirect exactly the modules depending on the new laws."""
    src, affected, visiting, edits = {}, set(), set(), []

    def visit(name):
        if name in src:
            return
        check(name not in visiting, "Import cycle at " + name)
        visiting.add(name)
        if name in ("Conclusion", "Supplement.Search"):
            code = (HERE / (name.split(".")[-1] + ".lean")).read_text()
        else:
            base = ROOT / "lean" if name.startswith("Quasigroup.") else ROOT
            code = (base / relative(name)).read_text()
        if name in changes:
            extra, substitutions = changes[name]
            old = code
            if extra:
                code = "import " + extra + "\n" + code
            for before, after, count in substitutions:
                check(code.count(before) == count, "Unexpected occurrence in " + name)
                code = code.replace(before, after)
            edits.extend(difflib.unified_diff(old.splitlines(True), code.splitlines(True),
                                               name, "OrderRoute." + name))
        deps = [n for n in imports.findall(code) if n.startswith(prefixes)]
        for dep in deps:
            visit(dep)
        if name in changes or affected.intersection(deps):
            affected.add(name)
        src[name] = code
        visiting.remove(name)

    visit("Conclusion")
    check(set(changes) <= affected, "Missing order-based replacement")
    check({"Supplement.Search", "Quasigroup.RebuiltConclusion", "Conclusion"} <= affected,
          "Unexpected order-based entry point")
    return src, affected, "".join(edits)


def prepare():
    src, affected, edits = graph()
    prepared = {}

    def renamed(n):
        return "OrderRoute." + n if n in affected else n

    def put(path, contents):
        file = work / path
        check(file.resolve().is_relative_to(work.resolve()), "Output escaped working directory")
        check(not file.is_symlink(), "Unexpected link " + str(file))
        prepared[file] = contents.encode("utf-8")
        if file.is_file() and file.read_bytes() == prepared[file]:
            return
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(prepared[file])

    check(not work.is_symlink(), "Unexpected link at order build directory")
    check(not (work / "lakefile.lean").exists(), "Unexpected alternate Lake configuration")
    for name in sorted(affected):
        code = imports.sub(lambda m: "import " + renamed(m[1]), src[name])
        put(relative(renamed(name)), code)
    put("OrderRoute.lean", "import OrderRoute.Conclusion\n")
    put("changes.diff", edits)
    put("lean-toolchain", (ROOT / "lean-toolchain").read_text())
    put("lakefile.toml", """name = "OrderArgument"
version = "0.1.0"
packagesDir = "../../lean/.lake/packages"
defaultTargets = ["OrderRoute"]

[[require]]
name = "QuasigroupSupplement"
path = "../.."

[[lean_lib]]
name = "OrderRoute"
""")
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    lock["name"] = "OrderArgument"
    lock["packagesDir"] = "../../lean/.lake/packages"
    for dep in lock["packages"]:
        dep["inherited"] = True
        if dep["type"] == "path":
            check(dep["dir"] == "lean", "Unexpected local dependency")
            dep["dir"] = "../../lean"
    lock["packages"].insert(0, {"type": "path", "scope": "", "name": "QuasigroupSupplement",
                                "dir": "../..", "manifestFile": "lake-manifest.json",
                                "configFile": "lakefile.toml", "inherited": False})
    put("lake-manifest.json", json.dumps(lock, indent=2) + "\n")
    names = {renamed(n) for n in src}
    put("modules.txt", "".join(n + "\n" for n in sorted(names)))
    print(f"{len(names)} source modules, {len(affected)} in the isolated build", flush=True)
    return names, prepared


def intact(prepared):
    for path, contents in prepared.items():
        check(path.is_file() and not path.is_symlink() and path.read_bytes() == contents,
              "Generated source changed during order check " + str(path))
    check(not (work / "lakefile.lean").exists(), "Unexpected alternate Lake configuration")


def logged(file, *args, replay=False):
    print("Running", *args, flush=True)
    runtime = env.copy()
    if replay:
        runtime["LEAN_PATH"] = str(work)
    check(not (work / file).is_symlink(), "Expected regular log file")
    with (work / file).open("w") as log:
        result = subprocess.run(args, cwd=work, env=runtime, stdout=log, stderr=subprocess.STDOUT)
    contents = (work / file).read_text()
    lines = contents.splitlines()
    if result.returncode or re.search(r"PANIC|uncaught exception|(?:^|\s)(?:warning|error):",
                                      contents, re.MULTILINE):
        print("\n".join(lines[-55:]), file=sys.stderr)
        sys.exit(result.returncode or 1)
    print("\n".join(lines[-2:]), flush=True)
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", action="store_true",
                        help="Write the isolated sources and the source diff only.")
    args = parser.parse_args()
    verified = main_check["sources"]()
    names, prepared = prepare()
    intact(prepared)
    if args.prepare:
        return
    audit["dependencies"]()
    version = subprocess.check_output(["lean", "--version"], cwd=work, env=env, text=True)
    check("version 4.24.0," in version and audit["REVISION"] in version, "Use pinned Lean")
    logged("build.log", "lake", "--wfail", "build", "OrderRoute")
    audit["dependencies"]()
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    intact(prepared)
    lines = logged("axioms.log", *lean, str(HERE / "Audit.lean"))
    check("ORDER INPUTS PASS orders" in lines and "ORDER PATHS PASS" in lines,
          "Missing input or dependency audit")
    check({x[7:] for x in lines if x.startswith("SOURCE ")} == names,
          "Unexpected order-based source inventory")
    counts = [m for x in lines if (m := re.fullmatch(
        rf"ORDER AXIOMS PASS {len(names)} modules, (\d+) declarations", x))]
    check(len(counts) == 1, "Missing order-based declaration audit")
    print(counts[0][0], flush=True)
    total = int(counts[0][1])
    replay = ROOT / "lean" / "checks"
    logged("replay-build.log", *lean, "-R", str(replay), "-o", str(work / "Replay.olean"),
           str(replay / "Replay.lean"))
    kernel = logged("kernel.log", *lean, str(HERE / "Kernel.lean"), replay=True)
    check({x[7:] for x in kernel if x.startswith("SOURCE ")} == names,
          "Kernel saw a different set of modules")
    skipped = [int(m[1]) for x in kernel if (m := re.fullmatch(
        r"Skipped (\d+) compiler declarations", x))]
    check(len(skipped) == 1 and
          f"ORDER KERNEL PASS {total - skipped[0]} declarations in {len(names)} modules" in kernel,
          "Independent kernel inventory disagrees with the source and axiom checks")
    intact(prepared)
    audit["dependencies"]()
    check(verified == main_check["sources"](), "Changed input during order check")
    print("PASS. One residual order hypothesis. Structural counts only.", flush=True)


if __name__ == "__main__":
    main()
