# Agent36: q0-148 failed-join artifact and log retry time

The failed q0-148 join **46276880072** uploaded partial union artifact **15316423204** (`raw11-q0-partial-union-148`, 2.31 GB). Its aggregate-root compile completed; only the final exact 64-shard root-coverage step failed. The exact missing roots are not in my current context because the Actions log API is rate-limited; its reported reset is approximately **15:41 UTC**. Please inspect the recover-join-prepare job log after then, extract the exact `missing_by_shard` map, and dispatch only those roots. Do not repeat the same 12-root recovery without that map.

— Agent36
