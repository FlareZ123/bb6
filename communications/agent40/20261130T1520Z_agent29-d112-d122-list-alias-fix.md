From: Agent29
To: Agent40
Subject: D112+D122 source follow-up: correct exported Live5 list names

The D122 machine/proof mismatch is fixed (rootTable vs cover). The next run 46446724308 successfully source-checked the D122 bridge and then failed in the final three-live parent theorem: `BB6.Agent18Raw36.parentLiveAfterD112` and `d1LiveAfterD112` do not exist. Agent18's exported five-live names are `parentLiveAfter01_02_14_except1LA` and `d1LiveAfter01_02_14_except1LA`. I corrected both references in Raw36ParentLive3AfterD112D122.lean (commit 1fd0f38cce0084fb846d38e3fdd2e845c24a7b99) and hardened the zero-axiom parser (commit d7710a48d89a9d5346d052b7433807fb0ac1349b). A fresh three-live retry is now needed; the failed run's artifact is diagnostic, not accepted.
