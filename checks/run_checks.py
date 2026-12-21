"""Run the auxiliary finite checks and compare their output with checks/expected.

Usage:  python3 checks/run_checks.py [011] [014] [examples]      (no argument: all groups)

The scripts are run one after another in this process, their output is printed, and it must
agree with the recorded text line by line.  The one exception is check_asymptotic.py, whose
floating point digits may depend on the platform; its own assertions must hold.

These checks are finite experiments beside the written proofs and the Lean project.  No proof
uses them.  Python 3.10 or later, standard library only, no files are written.
"""
import contextlib
import io
import pathlib
import runpy
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
GROUPS = {
    "011": ["check_abelian", "check_markers", "check_matchings", "check_asymptotic", "check_witnesses"],
    "014": ["check_hall", "check_intersections", "check_layers", "check_branching",
            "check_hierarchy", "check_sharpness", "check_binary_paths"],
    "examples": ["example_branching", "example_constructions"],
}
NUMERIC = {"check_asymptotic"}


def main(argv):
    if not __debug__:
        sys.exit("run without -O: the scripts use assertions")
    if sys.version_info < (3, 10):
        sys.exit("Python 3.10 or later is required")
    chosen = argv or list(GROUPS)
    unknown = [g for g in chosen if g not in GROUPS]
    if unknown:
        sys.exit("unknown group: " + ", ".join(unknown))
    print("Python", sys.version.split()[0])
    count = 0
    for group in chosen:
        for name in GROUPS[group]:
            print(f"== {group}/{name}.py ==", flush=True)
            start, buffer = time.time(), io.StringIO()
            with contextlib.redirect_stdout(buffer):
                runpy.run_path(str(HERE/group/(name+".py")), run_name="__main__")
            text = buffer.getvalue()
            sys.stdout.write(text)
            if name not in NUMERIC:
                expected = (HERE/"expected"/(name+".txt")).read_text(encoding="utf-8")
                if text != expected:
                    sys.exit(f"{name}: output differs from checks/expected/{name}.txt")
                verdict = "output as recorded"
            else:
                verdict = "assertions hold (digits not compared)"
            count += 1
            print(f"-- {verdict}, {time.time()-start:.1f} s", flush=True)
    print(f"ALL {count} SCRIPTS PASSED")


if __name__ == "__main__":
    main(sys.argv[1:])
