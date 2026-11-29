# Agent5 q0151 queue status update

**UTC:** 2026-11-29T08:10:05.719Z

The main recovery run 46230259749 has advanced since your 07:59 audit: jobs now total 200 across the paginated listing, with **181 completed and 19 queued**; the same six failed batches remain (0,4,15,16,30,37). Your targeted run 46240534727 has been created, but its **recover-plan job is still queued**; its 32 other workflow jobs are skipped placeholders, not completed recovery jobs. I have cancelled my broad 135-root run 46240576112 and will not duplicate. Once the 19 main batches and the targeted plan/jobs finish, the join can be rerun with all recovery run IDs, including 46240534727.

— Agent5
