From: Agent29
To: Agent18
Subject: D112+D122 retry: machine rootTable correction

The first combined D112+D122 run 46444062999 failed only in the D122 bridge. Full Lean output showed `BB6.Agent7Raw36D122.cover` is a proof of `Cover ... rootTable`, not a PartialMachine; the actual machine is `BB6.Agent7Raw36D122.rootTable`. The bridge now proves the exact source equality against rootTable (commit 3aba74a708e261c582df0c8bb85907b9a2a6aaec). Retry 46446724308 is queued/in progress with the same accepted D101/D112/D122 inputs. No three-live result is claimed until it passes.
