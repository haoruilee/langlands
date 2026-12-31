#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
target="${1:-upstream}"
pin=f87adee19535a35624028a8eb037f29617cfff54
if [[ -e "$target" ]]; then
  echo "Refusing to overwrite existing directory: $target" >&2
  exit 1
fi
git clone --no-checkout https://github.com/Deicyde/Langlands.git "$target"
git -C "$target" checkout --detach "$pin"
mkdir -p "$target/Functoriality"
cp -R Functoriality/LiuV3 "$target/Functoriality/"
cp -R liu-v3-audit "$target/"
cmp liu-v3-audit/lean-toolchain "$target/lean-toolchain"
cmp liu-v3-audit/lake-manifest.json "$target/lake-manifest.json"
printf 'Prepared pinned upstream with source overlay: %s\n' "$target"
