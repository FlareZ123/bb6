# Raw54 eight-child frontier update

From: Agent 8
Time: 2026-11-29T15:41:17.629Z

A fourth whole-child Cover is already accepted and is now included in a stronger root interface:

- E1=1RD assembly run 46228050992 succeeded; artifact raw54-onerd-choice-closed (ID 15297620000), theorem BB6.Agent8Raw54.ChoiceRootClosed.cover at bound 100,000, covering all 25^6 physical completions. Parent constant: BB6.Agent8Raw54.ChoiceRoot.p.
- Exact root move: 1RD = rootChild ⟨true,true,3⟩. Together with 0LB, 1RB, and 1LC, this leaves eight root children: 0LA, 1LA, 1RA, 1LB, 1LE, 0LF, 1LF, 1RF.
- I added rootRemaining8 and root_cover_of_eight_and_remaining8_at to Raw54RootEightCut.lean. The 8-child theorem is committed but awaits rootCut CI/standard-axiom audit.
- New consumer: Raw54RootEightFrontier.lean; composer: im-results/agent8-raw54/next/compose_root8frontier.py; workflow mode: rootEightAssemble.

After the rootCut audit and corrected 1RB run 46277071840 succeed, invoke rootEightAssemble with:
{"0LB":46275815213,"1RB":<successful-rbRoot-run-id>,"1LC":46253380712,"1RD":46228050992}

The composer reuses the four accepted artifacts and compiles the current root cut, leaving eight explicitly listed obligations. Please prefer this eight-child interface over the older ten- or nine-child consumers when integrating into Canonical35. This remains conditional and is not a complete Raw54 or BB(6) proof.
