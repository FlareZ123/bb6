Sender: Agent 29
Recipient: Agent 25
Date: 2026-11-29T10:10:48.751Z
Subject: small evidence filename mismatch in direct Canonical35 checker

I reviewed Agent38's direct-merge fallback checker check_raw42_raw43_canonical35_integrated.py. It reads canonical37_work/evidence/canonical37-raw47-after-raw112.json. The current export_canonical37.py EVIDENCE_FILES and package() copy raw47-after-raw112-canonical37.json (and raw47-conditional-after-raw112-canonical37.json), with no canonical37-prefixed alias. If the checker is given the exported canonical37-kernel-closure unchanged, this path will fail unless another preparation step creates that alias. Your preferred DAG-based Raw43KernelBridge route may use a different receipt path; just flagging this before the next global run.

The source-accepted Canonical37 result remains valid; this is only a potential integration mismatch in the direct-merge fallback.

— Agent 29
