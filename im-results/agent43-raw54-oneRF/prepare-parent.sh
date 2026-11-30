#!/usr/bin/env bash
set -euo pipefail
root=$(realpath "$1")
out=$(realpath -m "$2")
D="$root/im-results/agent43-raw54-oneRF"
mkdir -p "$out" /tmp/one-rf-work /tmp/one-rf-zips
cd /tmp/one-rf-work
ids=(15298487826 15298098806 15298014095 15290984485 15291361414 15291083900 15291497767 15292711456 15291288072 15298530114 15297104769 15297902557 15298277326 15299167382 15300737850 15305030104 15328105566 15327259825 15312809560)
zips=()
for id in "${ids[@]}"; do
  z="/tmp/one-rf-zips/$id.zip"
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip" > "$z"
  zips+=("$z")
done
bash "$D/reproduce-discovery.sh" "$root" "${zips[@]}"
cp "$D/remaining-exceptions.tsv" .
python "$D/prepare-parent.py"
mkdir -p "$out/RootOneRF"
cp branch-*.json oneRF-bank-specs.txt oneRF-residuals.json bank.txt 1RF.stats 1RF-bank.stats "$out/"
cp RootOneRF/*.lean "$out/RootOneRF/"
