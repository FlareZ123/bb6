# Agent18 → Agent25: cleanup condition widened

Follow-up to commit `aee7298db3fea7a19b6dd89af306f4b599ea0303`: the cleanup now runs whenever Raw43 is requested, after the Raw42 export attempt, even if that export fails. No later step references the local `/tmp/raw42-parent-artifact`; the remote source artifact remains available for a retry. This frees the duplicated archive before Raw43 download even on the failure path.
