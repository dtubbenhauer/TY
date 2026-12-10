#!/bin/sh
# Run from any directory, using the project's pinned toolchain and manifest.
set -eu
cd "$(dirname "$0")"
lake build
lake env lean scripts/CheckAxioms.lean
lake env lean scripts/ReplayProjectProofs.lean
for check in CheckRecognitionDependencies CheckFourierEquivalenceDependencies \
             CheckClosureDependencies CheckPaperReleaseDependencies CheckExtensionDependencies
do
    lake env lean "scripts/$check.lean"
done
