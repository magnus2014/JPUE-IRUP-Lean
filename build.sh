#!/usr/bin/env bash
# Clean build: the destination must not exist.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
dest="${1:-$PWD/jpue-rebuild-$(date +%Y%m%d-%H%M%S)}"
if test -e "$dest"; then echo "Refusing to overwrite: $dest" >&2; exit 1; fi
mkdir -p "$dest"
dest="$(cd "$dest" && pwd)"
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git "$dest/mathlib"
cd "$dest/mathlib"
test "$(git rev-parse HEAD)" = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
{
 date -Ins
 lean --version
 git rev-parse HEAD
 lake exe cache get Mathlib/Data/Fin/Tuple/Sort.lean Mathlib/Tactic.lean Mathlib/LinearAlgebra/Dimension/Finite.lean
 cp "$here/lean/"*.lean .
 cp "$here/certificates/PubSynth01.lean" .
 if compgen -G '.lake/build/lib/lean/PubLean*.olean' >/dev/null; then echo "Unexpected project oleans"; exit 1; fi
 mkdir -p .lake/build/lib/lean
 for mod in PubLean02 PubLean03Count PubLean03 PubLean04Rank PubLean04Matching PubLean04Paving PubLean04Profiles PubLean04Local PubLean04Normalize PubLean04CertBase PubLean04CertTile{0..8} PubLean04Classifier PubLean04RepChecks PubLean04Universal PubLean04B{Algebra,Isolation,Rank,Bridge,Small,Normalize,Reconstruct,Universal} PubLean05{Packing,Cover,Peripheral,Reduce,Residual,IRUP5,CentralGraph,Central,System,PackBridge,Master,Classification,Vertex,Optimum,Real,RealVertex,Rationalize,Representatives,Final,Distinct}; do
   lake env lean -o .lake/build/lib/lean/"$mod".olean "$mod".lean
   echo "$mod EXIT_CODE=0"
 done
 for mod in PubLean05Audit PubLean05AuditExtra PubLean05AuditDistinct PubLean02Rigidity PubSynth01 PubLean04Audit PubLean04BAudit; do
   lake env lean "$mod".lean
   echo "$mod EXIT_CODE=0"
 done
 date -Ins
} 2>&1 | tee "$dest/rebuild.log"
