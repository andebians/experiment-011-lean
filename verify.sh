#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lake build
lake env lean Audit.lean
lake env leanchecker -v MarkerRigidity
echo "leanchecker MarkerRigidity exited successfully"
