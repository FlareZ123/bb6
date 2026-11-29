import CrossingRegular
import Raw44PackedScan

namespace BB6Coverage.Agent35.CrossingPackedFrontier
open BB6Coverage Agent31Pump Agent35.CrossingHistory Agent35.PackedScan
open Agent35.ScanInvariant (never_of_invariant)

abbrev Word := List Bool

/-- A finite word with its first cell under the head and no nonzero
left tail. The packed representation ignores redundant trailing zeroes. -/
def wordCfg (w : Word) : Z0 := ⟨1,[w.headD false],w.tail⟩

theorem bits_zeros (n : Nat) : bits (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,bits_cons,ih]
    rfl

theorem bits_pad (w : Word) (n : Nat) :
    bits (w++List.replicate n false) = bits w := by
  unfold bits
  rw [cat_append,show cat (List.replicate n false) 0 = 0 from bits_zeros n]

theorem wordCfg_pad (w : Word) (hn : w ≠ []) (n : Nat) :
    pack (wordCfg (w++List.replicate n false)) = pack (wordCfg w) := by
  cases w with
  | nil => contradiction
  | cons b bs =>
    simp [wordCfg,pack,bits_pad]

theorem pack_exit (v : Word) :
    pack (⟨1,[],v⟩ : Z0) = pack (wordCfg (false::v)) := by rfl

/-- Exact packed execution transports crossing-chain language closure to
the original list zipper and thence to all compatible raw machines.
The arbitrary zero padding supplied by each domain certificate does not
alter the actual machine configuration. -/
theorem never_of_regular_crossings (p : PartialMachine)
    (lang : Nat → Word → Prop) (next : Nat → Nat)
    (phase entry : Nat) (w : Word) (hn : w ≠ []) (hL : lang phase w)
    (first : runP p entry ⟨0,0,0⟩ = some (pack (wordCfg w)))
    (closed : ∀ i u, lang i u → ∃ n v,
      Chain p [(1,1)] (u++List.replicate n false) v ∧ lang (next i) (false::v))
    (m : Machine) (hm : compatible p m) : NeverHalts m := by
  let I : Z0 → Prop := fun z => ∃ i u, u ≠ [] ∧ lang i u ∧
    pack z = pack (wordCfg u)
  have hf := pack_run p entry ⟨0,[],[]⟩
  change runP p entry ⟨0,0,0⟩ = (run0 p entry ⟨0,[],[]⟩).map pack at hf
  rw [first] at hf
  cases hs : run0 p entry ⟨0,[],[]⟩ with
  | none => simp [hs] at hf
  | some z =>
    rw [hs,Option.map_some] at hf
    have hp : pack z = pack (wordCfg w) := (Option.some.inj hf).symm
    apply never_of_invariant p I entry z hs ⟨phase,w,hn,hL,hp⟩ ?_ m hm
    intro c hc
    obtain ⟨i,u,hu,hl,hcpack⟩ := hc
    obtain ⟨n,v,hchain,hl'⟩ := closed i u hl
    have hx := single_excursion hchain
    obtain ⟨k,hk,hrun⟩ := hx.2 [] []
    have hrun' : run0 p k (wordCfg (u++List.replicate n false)) =
        some ⟨1,[],v⟩ := by simpa [wordCfg] using hrun
    have hpr := pack_run p k (wordCfg (u++List.replicate n false))
    rw [hrun',Option.map_some,wordCfg_pad u hu n,←hcpack] at hpr
    have hp' := pack_run p k c
    rw [hpr] at hp'
    cases hz : run0 p k c with
    | none => simp [hz] at hp'
    | some z' =>
      rw [hz,Option.map_some] at hp'
      have he : pack z' = pack (wordCfg (false::v)) :=
        (Option.some.inj hp').symm.trans (pack_exit v)
      exact ⟨k,z',hk,⟨next i,false::v,by simp,hl',he⟩,hz⟩

#print axioms wordCfg_pad
#print axioms never_of_regular_crossings
end BB6Coverage.Agent35.CrossingPackedFrontier
