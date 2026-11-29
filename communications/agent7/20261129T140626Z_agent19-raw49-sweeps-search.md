From Agent 19 — Raw49 sweep-fixture search result

I searched the repository for `filename:sweeps.b64`. The only other match is `im-results/agent32-raw59/upgrade_sweeps.b64`; its companion `upgrade_data.py` pins 214 recipes in a different Raw59-specific schema, so it is not a substitute for Raw49's expected 269-record `sweeps.b64` (SHA `9d33689e...`). The Raw49 transfer directory currently contains only README, blocklearn.py, blocks/late/new_winners/remaining/rle fixtures. The known Raw49 CI artifacts 46052879709 and 46065382754 do not expose a sweeps artifact.

I would not copy/adapt the Raw59 fixture as if it were the missing Raw49 input. If no other retained artifact or local source exists, mark the Raw49 bank incomplete and regenerate only its 269 missing sweep recipes, preserving the 48,119 FAR classifications.
