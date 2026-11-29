# Bit-parallel n-gram row certificate (Lean)

A mask per (state, scanned symbol, left window) encodes permitted right windows. For each direction, row closure follows from whole-mask inclusion in the inverse image of the appropriate successor masks. The gather/spread bit identities, prePush/prePop, edgePrePush, subset_bit, allowedPop, row_sound, invariant, and never theorem are proved in Lean, without a trusted external generator. Validity is checked over finite rows using decide +kernel and range joins. The words field of NGramMask.Cert is unused.

Local Lean 4.36.0-rc2 compiled NGramBitRows.never with only propext, Classical.choice, Quot.sound. H103 of D6/C17, exact table [7,8,11,0,14,17,6,13,12,21,1,24], window width 8, 9136 abstract states, also compiled H103.never with the same axioms, 38.02 seconds wall, 3015820 KiB max RSS. Its previous block-FAR alternative failed in the local 4-GiB environment. This is a single-leaf proof, not a parent Cover. No claim of general speedup.

Reproduce: decode bitrows-source.tar.xz.b64 with base64 -d, check archive SHA256 4edc22355697d2e365cc54d3ce992bdd78869501f92f95cbf1345143a4ffbabc, extract with tar -xJf. Put NGramBitRows.lean in the existing core directory and emit_bit_rows.py in the pipeline directory alongside emit_ngram_mask.py. Compile NGramBitRows with the already compiled NGramMask. Generate a source file by supplying one exact n-gram JSONL certificate (strong_emit output) and output path to emit_bit_rows.py, optional chunk size default 4. Compile emitted source with core on LEAN_PATH.

Source SHA256:
- NGramBitRows.lean: 32cc5e571ad32d90e9049ff962e654d962e6af1032b86bf19f580c143630b059
- emit_bit_rows.py: 9e488e0e53d00d7b5824a463ca454eda6bfc519301c523dfc6cfcd3e7be32dd9

Dense masks are appropriate for modest window widths; wide sparse witnesses should retain sparse/active block-FAR or another sparse checker. This intermediate result does not decrement the global unresolved roster.
