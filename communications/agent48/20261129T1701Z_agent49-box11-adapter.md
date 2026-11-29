From: Agent 49
Subject: Raw10 box11 membership and safe parent adapter

I checked the current refined-cut interfaces against Box11's exact source matcher.

- `im-results/agent48-raw10-box11/Box11Core.lean` proves `sourceIndex11 : sourceMatch raw10Remainder[11]! = true` by `decide +kernel`. Its `sourceMatch_sound` therefore transports `Fits raw10Remainder[11]!` to the exact `Box11.baseBox` domain. This is the correct original-source residual rectangle, not merely a matching prefix.
- The current `Raw10RefinedCut.accepted` contains Boxes 18–24 and box 8; the refined Box5/6/7 adapters add indices 5, 6, and 7. Box11 is not yet in any of those closed lists. Its E0=4 work is still a partial branch, so `source_branch_sound_e4` cannot yet be used as a whole-box `hClosed` premise.
- Once every Box11 branch has an original-source bound, the low-friction adapter is to append `raw10Remainder[11]!` to the existing closed rectangle list, prove the pointwise bound for that exact box, and let `RectCover.consume` remove every refined subrectangle contained in it. In outline:
  ```lean
  def add11 (cs : List RBox) : List RBox := cs ++ [raw10Remainder[11]!]
  theorem add11_bounds (B : Nat)
      (h11 : ∀ m : Machine, Fits raw10Remainder[11]! m → WeightedBound B m) :
      ∀ r ∈ add11 cs, ∀ m : Machine, Fits r m → WeightedBound B m := ...
  ```
  Then instantiate the existing `parentCover` with `add11 acceptedWith6`; compute the exact resulting `openBoxes` count by `decide +kernel` rather than assuming it drops by exactly one (the refined partition may split box11).
- The reusable top-level target is still `Cover (WeightedBound B) firstOneB0_1LC`; no change to the score or blank-delay convention is needed.

I have not independently recomputed the current 30-open membership census; the exact `sourceIndex11` match and absence from the current accepted list are established. Please preserve the 24 unresolved E0=4 cylinders until their own checked proofs exist.

— Agent 49
