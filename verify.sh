#!/bin/sh
# Experiment 011 with the reconstruction modules from 014.
# Set SKIP_CACHE=1 after fetching the pinned dependencies and Mathlib cache.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
export PATH="$HOME/.elan/bin:$PATH"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
SRC=$(find PowerMaps.lean PowerMaps -name '*.lean' | sort)
FORBIDDEN='sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|implemented_by|extern|unsafe|skipKernelTC'
step() {
  echo "== $1 =="
  date -u +"%Y-%m-%dT%H:%M:%SZ"
}

step "1. environment"
uname -sm
echo "lean-toolchain: $(cat lean-toolchain)"
lake --version
lean --version

step "2. sources (sha256)"
shasum -a 256 lean-toolchain lakefile.toml lake-manifest.json verify.sh $SRC

step "3. text scan of the sources for forbidden words"
set +e
grep -n -w -E "$FORBIDDEN" $SRC > "$TMP/scan.txt"
status=$?
set -e
if [ "$status" -eq 0 ]; then
  cat "$TMP/scan.txt"
  echo "forbidden word found (lines above)"
  exit 1
elif [ "$status" -ne 1 ]; then
  echo "grep failed (exit status $status)"
  exit 1
fi
echo "none of $(echo "$FORBIDDEN" | tr '|' ' ') found in $(echo "$SRC" | wc -l | tr -d ' ') files"

if [ "${SKIP_CACHE:-0}" != "1" ]; then
  step "4. fetching the dependencies and the prebuilt Mathlib files"
  lake exe cache get
else
  step "4. download skipped (SKIP_CACHE=1)"
fi

step "5. dependencies against lake-manifest.json"
for p in .lake/packages/*; do
  printf "%s %s\n" "$(basename "$p")" "$(git -C "$p" rev-parse HEAD)"
done > "$TMP/revs.txt"
cat "$TMP/revs.txt"
python3 -I - "$TMP/revs.txt" <<'PY'
import json, sys
want = {p["name"]: p["rev"] for p in json.load(open("lake-manifest.json"))["packages"]}
have = dict(line.split() for line in open(sys.argv[1]) if line.strip())
bad = [n for n in want if have.get(n) != want[n]]
if bad:
    sys.exit("not at the pinned commit: " + ", ".join(bad))
print(f"all {len(want)} dependencies at the commits of lake-manifest.json")
PY

step "6. build (lake build)"
lake build

step "7. check all 25 named results and their axiom dependencies"
lake env lean PowerMaps.lean > "$TMP/axioms.txt" 2>&1 || { cat "$TMP/axioms.txt"; exit 1; }
cat "$TMP/axioms.txt"
python3 -I - "$TMP/axioms.txt" <<'PY'
import re, sys
from pathlib import Path
names = re.findall(r'^#print axioms (\S+)$', Path('PowerMaps.lean').read_text(), re.M)
audit = Path('PowerMaps/Audit/Statements.lean').read_text()
if len(set(names)) != 25 or names != re.findall(r'^#check (\S+)$', audit, re.M):
    sys.exit('statement list mismatch')
mods = {p.stem for p in Path('PowerMaps').glob('*.lean')}
if len(mods) != 76 or mods != set(re.findall(r'^import PowerMaps\.(\w+)$', audit, re.M)):
    sys.exit('audit must import every proof module')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
lines = Path(sys.argv[1]).read_text().splitlines()
for name in names:
    entries = [s for s in lines if s.startswith("'" + name + "' ")]
    if len(entries) != 1:
        sys.exit('missing or duplicate axiom report for ' + name)
    tail = entries[0].split("' ", 1)[1]
    if tail == 'does not depend on any axioms':
        continue
    match = re.fullmatch(r'depends on axioms: \[(.*)\]', tail)
    if not match or not set(match[1].split(', ')) <= allowed:
        sys.exit('unexpected axiom report: ' + entries[0])
print('25 statements checked against the standard axiom allowlist')
PY

step "8. kernel replay of all modules including audit and root"
lake env leanchecker -v > "$TMP/replay.txt" 2>&1 || { cat "$TMP/replay.txt"; exit 1; }
cat "$TMP/replay.txt"
find PowerMaps.lean PowerMaps -name '*.lean' | sed -e 's/\.lean$//' -e 's#/#.#g' | sort > "$TMP/want.txt"
sed -n 's/^replaying //p' "$TMP/replay.txt" | sort > "$TMP/have.txt"
diff -u "$TMP/want.txt" "$TMP/have.txt"
echo "leanchecker: OK (78 modules)"
date -u +"%Y-%m-%dT%H:%M:%SZ"
echo "== done: all checks passed =="
