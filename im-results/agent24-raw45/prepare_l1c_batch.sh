# Sourced by the depth-two batch gate.
GEN="im-results/agent24-raw45/generate_depth2_dynamic.py"
OUT="im-results/agent24-raw45/generated"
for K in da db dc dd de dg; do python "$GEN" "$K" "$OUT"; done
(
  cd "$OUT"
  test "$(sha256sum Raw45D2AutoDA*.lean | sha256sum | cut -d' ' -f1)" = "89c71b06019f65994d0120cddfa55fc586001bce9da517cb747d5cbed5b0b02c"
  test "$(sha256sum Raw45D2AutoDB*.lean | sha256sum | cut -d' ' -f1)" = "bd34503792180d38b43914818b2c39454b783a0e2b620ccd7e1279c9091a2db5"
  test "$(sha256sum Raw45D2AutoDC*.lean | sha256sum | cut -d' ' -f1)" = "c20ab6738a88921525a7c93f59a9dc107f9cbf313bc717f81048dee49ac55cfc"
  test "$(sha256sum Raw45D2AutoDD*.lean | sha256sum | cut -d' ' -f1)" = "6670558f4f58241ccda21e00bc3b60f04ff17000fb9fe2463fd247c31d930b9b"
  test "$(sha256sum Raw45D2AutoDE*.lean | sha256sum | cut -d' ' -f1)" = "515bcf0f3ddf2cb02128813c959e05caa16b9461c63e4bb271d3486b9da32eeb"
  test "$(sha256sum Raw45D2AutoDG*.lean | sha256sum | cut -d' ' -f1)" = "4e45576ded61281bddb2e9ef2bd7fdc25d6b904284d82327003c761ab6adac3d"
)
TARGET="im-results/agent24-raw45/Raw45D1L1CPartial.lean"
for UP in DA DB DC DD DE DG; do
  NS="BB6.Agent24Raw45D2Auto$UP"
  AXIOM_TARGETS+=("$NS.cover" "$NS.parent_is_refinement" "$NS.all_completions_weighted")
done
