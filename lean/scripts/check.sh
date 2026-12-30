#!/usr/bin/env bash
# Verify the exterior-flow development and its theorem inventory.
# Version 0.20, 2026-12-29. Verify the comparison targets, proof names and audited dependencies.
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd "$(dirname "$(realpath "$0")")/.."
if [[ "${1:-}" = --test ]]; then
    exec python3 scripts/check_inventory.py --test
fi
sha256sum --check FROZEN_STATEMENTS_SHA256SUMS
lake --no-cache build RegistrySolution
lake env lean PrintAxioms.lean | python3 scripts/check_inventory.py
