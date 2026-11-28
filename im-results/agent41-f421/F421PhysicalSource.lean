import F421CreditSource
import F421FirstSeed
import F421PhysicalLedger

set_option linter.unusedSimpArgs false

namespace F421PhysicalSource
open F421CreditLedger F421SecondaryLifetimes F421TertiaryGuard BB6Coverage.Agent41F421.EpochWords
open F421PhysicalLedger (physical physicalIterate)

theorem sweep_eq (d : Nat) (ts : List Tag) : F421PhysicalLedger.sweep d ts=tagAux d ts := by
  induction ts generalizing d with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨l,q⟩
    by_cases h : l=1 <;> simp only [F421PhysicalLedger.sweep,tagAux,h,ite_true,ite_false,ih]

theorem last_eq (p : Nat) (ts : List Tag) : F421PhysicalLedger.lastCredit p ts=creditLast p ts := by
  induction ts generalizing p with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨l,q⟩; exact ih q

theorem next_eq (ts : List Tag) : F421PhysicalLedger.next ts=tagNext ts := by
  simp only [F421PhysicalLedger.next,tagNext,sweep_eq,last_eq]

theorem iterate_eq (k : Nat) (ts : List Tag) : F421PhysicalLedger.iterate k ts=tagIter k ts := by
  induction k generalizing ts with
  | zero => rfl
  | succ k ih => simp only [F421PhysicalLedger.iterate,tagIter,next_eq,ih]

theorem physical_source (B k : Nat) (ts : List Tag) (hB : 0<B) :
    physicalIterate B k (physical B ts)=physical B (tagIter k ts) := by
  rw [F421PhysicalLedger.physical_iterate B k ts hB,iterate_eq]

/-- Both actual source coordinates are recovered from the physical tags.
    This uses no order assumption on the numeric witnesses. -/
def decode (B prev : Nat) : List Tag → List PC
  | [] => []
  | (p,q)::ts => ⟨p,q-prev-B⟩::decode (2*B) q ts

theorem decode_exact (B prev : Nat) (ts : List Tag) (cs : List PC)
    (hp : pProjection cs=physicalP B (ts.map Prod.fst))
    (hq : augQ B cs=creditDiff prev ts) : decode B prev (physical B ts)=cs := by
  induction ts generalizing B prev cs with
  | nil =>
    cases cs with
    | nil => rfl
    | cons c cs => simp [pProjection,physicalP] at hp
  | cons x xs ih =>
    rcases x with ⟨l,q⟩
    cases cs with
    | nil => simp [pProjection,physicalP] at hp
    | cons c cs =>
      simp only [pProjection,List.map_cons,physicalP,Prod.fst,List.cons.injEq] at hp
      simp only [augQ,creditDiff,List.cons.injEq] at hq
      have hh := ih (2*B) q cs hp.2 hq.2
      simp only [physical,decode,hh,List.cons.injEq,eq_self_iff_true,and_true]
      cases c with
      | mk p z => simp only [Cell.p,Cell.q] at hp hq; congr 1 <;> omega

theorem decode_length (B prev : Nat) (ts : List Tag) : (decode B prev ts).length=ts.length := by
  induction ts generalizing B prev with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨p,q⟩; simp [decode,ih]

/-- The original-source symbolic secondary iterate is exactly the decoded
    output of any sound physical-coordinate checker. -/
theorem firstPhysicalEndpoint (ts : List Tag)
    (he : physicalIterate 4 32750 (physical 4 firstTags)=ts) :
    let ds:=F421PhysicalSource.decode 4 0 ts
    sIter 32750 (2047,3071,firstPrimary) =
      (2*2^(ds.length+2)-1,3*2^(ds.length+2)-1,⟨2818045,131073⟩::⟨6946811,2883586⟩::ds) := by
  obtain ⟨a,b,cs,hs,hp,hq,ha,hb⟩:=firstCreditEndpoint
  have hd:=decode_exact 4 0 (tagIter 32750 firstTags) cs hp hq
  rw [←physical_source 4 32750 firstTags (by decide),he] at hd
  dsimp only
  rw [hd,←ha,←hb]
  exact hs

#print axioms firstPhysicalEndpoint
end F421PhysicalSource

namespace BB6Coverage.Agent41F421.Compressed
open BB6Coverage Agent31Pump Agent50Zipper EpochWords F421PhysicalSource F421CreditLedger
open F421PhysicalLedger (physical physicalIterate)

/-- Transport a verified physical certificate to the actual blank-start
    frontier, preserving the exact complete tape word. -/
theorem blankFirstPhysicalEndpoint (m : Machine) (hm : compatible table m) (ts : List Tag)
    (he : physicalIterate 4 32750 (physical 4 firstTags)=ts) :
    ∃ n pos, 24+seedBound+32750≤n ∧
      run m n blank = some (embed ⟨3,pos,
        sbody (2*2^((F421PhysicalSource.decode 4 0 ts).length+2)-1) (3*2^((F421PhysicalSource.decode 4 0 ts).length+2)-1)
          1671166 229374 (⟨2818045,131073⟩::⟨6946811,2883586⟩::F421PhysicalSource.decode 4 0 ts)
          (sTailFinal firstTail) (spell firstSuffix),[true]⟩) := by
  obtain ⟨n,pos,hn,hr⟩:=blankFirstSecondaryZero m hm
  have h:=firstPhysicalEndpoint ts he
  refine ⟨n,pos,hn,?_⟩
  simpa only [secondaryZeroWord,h,show 1703916-32750=1671166 by decide,
    show 262124-32750=229374 by decide] using hr

#print axioms blankFirstPhysicalEndpoint
end BB6Coverage.Agent41F421.Compressed
