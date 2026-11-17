#!/usr/bin/env bash
# Fetch the PTX ISA specification from NVIDIA's documentation site into spec/.
#
# The spec is NVIDIA's copyrighted material, so it is not committed: spec/ is
# gitignored and this script reproduces it. Every file is pinned by SHA-256, so
# a silent change upstream makes the script fail instead of changing the
# reference the formalization cites.
#
# Usage: scripts/fetch-spec.sh
set -euo pipefail

cd "$(dirname "$0")/.."
mkdir -p spec

# name | url | sha256
#
# The HTML is the single-page edition (good for searching and section anchors,
# but its figures are not fetched); the PDF is the complete document.
# The HTML URL is not versioned: it always serves the newest spec. When NVIDIA
# publishes a newer version the checksum fails; switch to the archive URL for
# the CUDA release that shipped this version, once one exists.
FILES='
ptx-isa-9.5.html|https://docs.nvidia.com/cuda/parallel-thread-execution/index.html|3a4fe2a0dff0320a46e140b52d913839c8cd3dc0227b9809a46e116ab5b0a0a3
ptx-isa-9.5.pdf|https://docs.nvidia.com/cuda/pdf/ptx_isa_9.5.pdf|e2934fdad556d003e43a756dca896f87bfcff0c9fff3578722161dbbd1bde41d
'

sha() { sha256sum "$1" | cut -d' ' -f1; }

status=0
while IFS='|' read -r name url want; do
  [[ -z "$name" ]] && continue
  dest="spec/$name"
  if [[ -f "$dest" && "$(sha "$dest")" == "$want" ]]; then
    echo "ok        $name"
    continue
  fi
  tmp="$(mktemp "spec/.fetch.XXXXXX")"
  if ! curl -fsSL --max-time 600 -o "$tmp" "$url"; then
    rm -f "$tmp"
    echo "FAILED    $name: download failed ($url)" >&2
    status=1
    continue
  fi
  got="$(sha "$tmp")"
  if [[ "$got" != "$want" ]]; then
    mv "$tmp" "$dest.mismatch"
    echo "MISMATCH  $name: expected $want, got $got" >&2
    echo "          upstream changed; the download is kept as $dest.mismatch" >&2
    status=1
    continue
  fi
  chmod 644 "$tmp"
  mv "$tmp" "$dest"
  echo "fetched   $name"
done <<< "$FILES"

exit "$status"
