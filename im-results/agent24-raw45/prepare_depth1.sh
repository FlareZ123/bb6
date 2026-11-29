# Sourced by the Raw45 source gate; preserve the exact target metadata.
case "$RAW45_TARGET" in
  depth1-ld)
    GEN="im-results/agent24-raw45/generate_depth2_ld.py"
    OUT="im-results/agent24-raw45/generated"
    python im-results/agent24-raw45/generate_depth2_covers.py b "$OUT"
    python im-results/agent24-raw45/generate_depth2_extended.py f "$OUT"
    for K in t u v w; do python "$GEN" "$K" "$OUT"; done
    (
      cd "$OUT"
      test "$(sha256sum Raw45D2AutoT*.lean | sha256sum | cut -d' ' -f1)" = "fdf67bc71663075e25acb864b4a52b241d598fb7bc3305147bb38783f0f5c07d"
      test "$(sha256sum Raw45D2AutoU*.lean | sha256sum | cut -d' ' -f1)" = "79142365fd9e115663c3f52d424a51abd723726d43e183308a7bf552f197a68b"
      test "$(sha256sum Raw45D2AutoV*.lean | sha256sum | cut -d' ' -f1)" = "cea83419465fd7b7243cf5d464c8d244d8e0e64703020d2e7085bc41a857daa6"
      test "$(sha256sum Raw45D2AutoW*.lean | sha256sum | cut -d' ' -f1)" = "104ecb3a85ab0ebf66e24f0fdc878e19003811cea4e06e26918311ab6308aa1e"
    )
    TARGET="im-results/agent24-raw45/Raw45D1LD.lean"
    NS="BB6.Agent24Raw45D1LD"
    AXIOM_TARGETS=("$NS.cover" "$NS.parent_is_refinement" "$NS.all_completions_weighted" "BB6.Agent24Raw45CounterPump.counter")
    EXTRA_ARGS=(--manifest /tmp/agent24-d3-full0/manifest.json --label "Raw45 B1=0LD" --theorem "$NS.cover" --parent-table "1RB---_1RC0LD_0RD---_1LD1RB_------_------" --weighted-bound 10000 --artifact-name "raw45-depth1-ld" --provenance-input "$GEN")
    ;;
  depth1-lc)
    GEN="im-results/agent24-raw45/generate_depth2_synth.py"
    OUT="im-results/agent24-raw45/generated"
    python im-results/agent24-raw45/generate_depth2_covers.py a "$OUT"
    python im-results/agent24-raw45/generate_depth2_extended.py e "$OUT"
    for K in p q r s; do python "$GEN" "$K" "$OUT"; done
    TARGET="im-results/agent24-raw45/Raw45D1LC.lean"
    NS="BB6.Agent24Raw45D1LC"
    AXIOM_TARGETS=("$NS.cover" "$NS.parent_is_refinement" "$NS.all_completions_weighted" "BB6.Agent24Raw45SwapWeighted.swapCover")
    EXTRA_ARGS=(--manifest /tmp/agent24-d3-full0/manifest.json --label "Raw45 B1=0LC" --theorem "$NS.cover" --parent-table "1RB---_1RC0LC_0RD---_1LD1RB_------_------" --weighted-bound 10000 --artifact-name "raw45-depth1-lc" --provenance-input "$GEN")
    ;;
  depth1-rc)
    GEN="im-results/agent24-raw45/generate_depth2_synth.py"
    OUT="im-results/agent24-raw45/generated"
    for K in i j l m; do python "$GEN" "$K" "$OUT"; done
    TARGET="im-results/agent24-raw45/Raw45D1RC.lean"
    NS="BB6.Agent24Raw45D1RC"
    AXIOM_TARGETS=("$NS.cover" "$NS.parent_is_refinement" "$NS.all_completions_weighted" "BB6.Agent24Raw45SwapWeighted.swapCover")
    EXTRA_ARGS=(--manifest /tmp/agent24-d3-full0/manifest.json --label "Raw45 B1=0RC" --theorem "$NS.cover" --parent-table "1RB---_1RC0RC_0RD---_1LD1RB_------_------" --weighted-bound 10000 --artifact-name "raw45-depth1-rc" --provenance-input "$GEN")
    ;;
  depth1-r1c)
    GEN="im-results/agent24-raw45/generate_depth2_r1c.py"
    OUT="im-results/agent24-raw45/generated"
    for K in aa ab ac ad ae af; do python "$GEN" "$K" "$OUT"; done
    (
      cd "$OUT"
      test "$(sha256sum Raw45D2AutoAA*.lean | sha256sum | cut -d' ' -f1)" = "0ff461a07b040e450da20624e46d88ce54565262f83051a30b09a8af88f57608"
      test "$(sha256sum Raw45D2AutoAB*.lean | sha256sum | cut -d' ' -f1)" = "704f7637c767a571f3a69a1b44a3f8c187f645238efd741467049544855a9830"
      test "$(sha256sum Raw45D2AutoAC*.lean | sha256sum | cut -d' ' -f1)" = "019ffe5c3b85a6cc11adea90c3e4c741602698825bb630e80088675c71c208c1"
      test "$(sha256sum Raw45D2AutoAD*.lean | sha256sum | cut -d' ' -f1)" = "6dee6b21a8f0eb8676a96bacf9fad2af2d6bf27471d8d6e95486a403c30e0700"
      test "$(sha256sum Raw45D2AutoAE*.lean | sha256sum | cut -d' ' -f1)" = "bd63ac14837227d80b98a664d3e55ca5585562a2f3b616ba629699af4cc1756e"
      test "$(sha256sum Raw45D2AutoAF*.lean | sha256sum | cut -d' ' -f1)" = "003064d45bca90c9785ce7abaa532470182e8f540739529336859f2fd62d7f4f"
    )
    TARGET="im-results/agent24-raw45/Raw45D1R1C.lean"
    NS="BB6.Agent24Raw45D1R1C"
    AXIOM_TARGETS=("$NS.cover" "$NS.parent_is_refinement" "$NS.all_completions_weighted")
    EXTRA_ARGS=(--manifest /tmp/agent24-d3-full0/manifest.json --label "Raw45 B1=1RC" --theorem "$NS.cover" --parent-table "1RB---_1RC1RC_0RD---_1LD1RB_------_------" --weighted-bound 10000 --artifact-name "raw45-depth1-r1c" --provenance-input "$GEN")
    ;;
  depth1-l1c)
    source im-results/agent24-raw45/prepare_l1c_batch.sh
    for K in df dh; do python "$GEN" "$K" "$OUT"; done
    TARGET="im-results/agent24-raw45/Raw45D1L1C.lean"
    NS="BB6.Agent24Raw45D1L1C"
    AXIOM_TARGETS=("$NS.cover" "$NS.parent_is_refinement" "$NS.all_completions_weighted")
    EXTRA_ARGS=(--manifest /tmp/agent24-d3-full0/manifest.json --label "Raw45 B1=1LC" --theorem "$NS.cover" --parent-table "1RB---_1RC1LC_0RD---_1LD1RB_------_------" --weighted-bound 10000 --artifact-name "raw45-depth1-l1c" --provenance-input "$GEN")
    ;;
  *) echo "unknown depth-one target: $RAW45_TARGET" >&2; exit 2 ;;
esac
