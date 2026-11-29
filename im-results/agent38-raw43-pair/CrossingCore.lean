import SparseZipper
namespace BB6Coverage.Agent38Crossing
open BB6Coverage Agent50Zipper
abbrev Q := Fin 6
abbrev W := List Bool
abbrev H := List (Q × Q)

/-- A finite excursion into a nonempty interval, terminating to its left. -/
inductive Exc (p : PartialMachine) : Q → W → Q → W → Prop
  | left {q r x y w} (h : p (q,x) = some (some ⟨y,false,r⟩)) :
      Exc p q (x::w) r (y::w)
  | right {q q₁ q₂ r x y w v out}
      (h : p (q,x) = some (some ⟨y,true,q₁⟩))
      (sub : Exc p q₁ w q₂ v) (rest : Exc p q₂ (y::v) r out) :
      Exc p q (x::w) r out

theorem Exc.nonempty {p q w r v} (h : Exc p q w r v) : w ≠ [] ∧ v ≠ [] := by
  induction h with
  | left => simp
  | right _ _ _ _ ih => exact ⟨by simp,ih.2⟩

theorem Exc.sound {p q w r v} (h : Exc p q w r v) (i : Int) (L R : W) :
    ∃ n, 0 < n ∧ zrun p n ⟨q,i,w.headD false::L,w.tail++R⟩ = some ⟨r,i-1,L,v++R⟩ := by
  induction h generalizing i L R with
  | @left q r x y w h =>
    refine ⟨1,by decide,?_⟩
    simp [zrun,step,move,h]
  | @right q q₁ q₂ r x y w v out h sub rest ihSub ihRest =>
    obtain ⟨nw,nv⟩ := sub.nonempty
    cases w with
    | nil => contradiction
    | cons b w =>
      cases v with
      | nil => contradiction
      | cons c v =>
        obtain ⟨n,hn,hs⟩ := ihSub (i+1) (y::L) R
        obtain ⟨k,hk,hr⟩ := ihRest i L R
        have hstep : zrun p 1 ⟨q,i,x::L,(b::w)++R⟩ = some ⟨q₁,i+1,b::y::L,w++R⟩ := by
          simp [zrun,step,move,h]
        rw [show i+1-1=i by omega] at hs
        exact ⟨1+n+k,by omega,join (join hstep hs) hr⟩

/-- Successive excursions across a boundary. -/
inductive Schedule (p : PartialMachine) : H → W → W → Prop
  | nil (w : W) : Schedule p [] w w
  | cons {q r h w v out} (e : Exc p q w r v) (rest : Schedule p h v out) :
      Schedule p ((q,r)::h) w out

theorem Schedule.split {p a b w v} (h : Schedule p (a++b) w v) :
    ∃ u, Schedule p a w u ∧ Schedule p b u v := by
  induction a generalizing w with
  | nil => exact ⟨w,.nil w,h⟩
  | cons e a ih =>
    cases e with
    | mk q r =>
      cases h with
      | cons first rest =>
        obtain ⟨u,ha,hb⟩ := ih rest
        exact ⟨u,.cons first ha,hb⟩

/-- One cell's local actions during an excursion from its left. -/
inductive LocalExc (p : PartialMachine) : Q → Bool → Q → Bool → H → Prop
  | left {q r x y} (h : p (q,x) = some (some ⟨y,false,r⟩)) :
      LocalExc p q x r y []
  | right {q q₁ q₂ r x y z h}
      (m : p (q,x) = some (some ⟨y,true,q₁⟩))
      (rest : LocalExc p q₂ y r z h) :
      LocalExc p q x r z ((q₁,q₂)::h)

/-- A cell's entire crossing schedule, linking its two boundary histories. -/
inductive LocalSchedule (p : PartialMachine) : Bool → Bool → H → H → Prop
  | nil (x : Bool) : LocalSchedule p x x [] []
  | cons {q r x y z a b h}
      (first : LocalExc p q x r y a)
      (rest : LocalSchedule p y z h b) :
      LocalSchedule p x z ((q,r)::h) (a++b)

theorem LocalExc.lift {p q x r y h} (e : LocalExc p q x r y h)
    {w v} (s : Schedule p h w v) : Exc p q (x::w) r (y::v) := by
  induction e generalizing w v with
  | left m => cases s; exact .left m
  | right m rest ih =>
    cases s with
    | cons first tail => exact .right m first (ih tail)

theorem LocalSchedule.lift {p x y a b} (e : LocalSchedule p x y a b)
    {w v} (s : Schedule p b w v) : Schedule p a (x::w) (y::v) := by
  induction e generalizing w v with
  | nil => cases s; exact .nil _
  | cons first rest ih =>
    obtain ⟨u,s₁,s₂⟩ := s.split
    exact .cons (first.lift s₁) (ih s₂)

inductive Chain (p : PartialMachine) : H → W → W → H → Prop
  | nil (h : H) : Chain p h [] [] h
  | cons {a b c x y w v} (e : LocalSchedule p x y a b)
      (tail : Chain p b w v c) : Chain p a (x::w) (y::v) c

theorem Chain.sound {p a w v b} (c : Chain p a w v b) {u z}
    (s : Schedule p b u z) : Schedule p a (w++u) (v++z) := by
  induction c with
  | nil => exact s
  | cons e _ ih => exact e.lift (ih s)

theorem Chain.return_sound {p w v} (c : Chain p [(1,1)] w v []) (i : Int) (L R : W) :
    ∃ n, 0 < n ∧ zrun p n ⟨1,i,w.headD false::L,w.tail++R⟩ = some ⟨1,i-1,L,v++R⟩ := by
  have s := c.sound (Schedule.nil (p:=p) [])
  simp only [List.append_nil] at s
  cases s with
  | cons first rest => cases rest; exact first.sound i L R

end BB6Coverage.Agent38Crossing

namespace BB6Coverage.Agent38Crossing
open BB6Coverage Agent50Zipper

/-- Zero extension represents exactly the same infinite binary tape. -/
theorem getD_pad (w : W) (k j : Nat) :
    (w ++ List.replicate k false).getD j false = w.getD j false := by
  induction w generalizing j with
  | nil =>
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      cases j with
      | zero => rfl
      | succ j => simpa [List.replicate_succ] using ih j
  | cons b w ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

def frontier (i : Int) (w : W) : Z := ⟨1,i,[w.headD false],w.tail⟩

theorem frontier_pad (i : Int) (w : W) (k : Nat) :
    embed (frontier i (w ++ List.replicate k false)) = embed (frontier i w) := by
  cases w with
  | nil =>
    cases k with
    | zero => rfl
    | succ k =>
      unfold embed frontier
      congr 1
      funext j
      simp only [List.append_nil, List.nil_append, List.replicate_succ, List.headD_cons, List.tail_cons, atCell]
      split
      · rfl
      · exact getD_pad [] k _
  | cons b w =>
    unfold embed frontier
    congr 1
    funext j
    simp only [List.cons_append,List.headD_cons,List.tail_cons,atCell]
    split
    · rfl
    · exact getD_pad w k _

/-- One accepted crossing chain yields a raw run to the next frontier. -/
theorem raw_return {p m w v} (hm : compatible p m) (c : Chain p [(1,1)] w v []) (i : Int) :
    ∃ n, 0 < n ∧ run m n (embed (frontier i w)) = some (embed (frontier (i-1) (false::v))) := by
  obtain ⟨n,hn,hr⟩ := c.return_sound i [] []
  simp only [List.append_nil] at hr
  refine ⟨n,hn,?_⟩
  have h := zrun_sound p m hm n _ _ hr
  change run m n (embed (frontier i w)) = some (embed ⟨1,i-1,[false],v⟩)
  have eq : embed (⟨1,i-1,[],v⟩ : Z) = embed ⟨1,i-1,[false],v⟩ := by
    unfold embed
    congr 1
    funext j
    simp only [atCell]
    split <;> simp [List.getD]
    rename_i hj
    cases (i-1-j).toNat <;> rfl
  rw [← eq]
  exact h

/-- An invariant with positive return lengths proves every finite prefix live. -/
theorem never_of_returns (m : Machine) (good : Config → Prop) (entry : Nat) (c : Config)
    (first : run m entry blank = some c) (init : good c)
    (closed : ∀ c, good c → ∃ n d, 0 < n ∧ good d ∧ run m n c = some d) : NeverHalts m := by
  have live : ∀ k : Nat, ∃ t d, k ≤ t ∧ good d ∧ run m t blank = some d := by
    intro k
    induction k with
    | zero => exact ⟨entry,c,by omega,init,first⟩
    | succ k ih =>
      obtain ⟨t,d,ht,hd,hr⟩ := ih
      obtain ⟨n,e,hn,he,hs⟩ := closed d hd
      refine ⟨t+n,e,by omega,he,?_⟩
      rw [run_append,hr]
      exact hs
  intro k
  obtain ⟨t,d,ht,_,hr⟩ := live k
  cases h : run m k blank with
  | some x => rfl
  | none =>
    have h' := run_none_add m blank k (t-k) h
    rw [show k+(t-k)=t by omega,hr] at h'
    contradiction

#print axioms Chain.return_sound
#print axioms raw_return
#print axioms never_of_returns
end BB6Coverage.Agent38Crossing
