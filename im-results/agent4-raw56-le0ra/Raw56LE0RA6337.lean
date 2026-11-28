import Raw56LE0RACounter

set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56LE0RA.Counter6337
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent4Raw56LE0RA.Counter

inductive Variant where
  | a | b | c
  deriving DecidableEq

def table (v : Variant) : PartialMachine := fun s =>
  match s.1.val,s.2 with
  | 0,false => some (some ⟨true,true,1⟩)
  | 1,false => some (some ⟨true,true,2⟩)
  | 1,true => some (some ⟨false,true,5⟩)
  | 2,false => some (some ⟨false,true,3⟩)
  | 2,true => some (some ⟨true,true,1⟩)
  | 3,false => some (some ⟨true,false,3⟩)
  | 3,true => some (some ⟨true,false,4⟩)
  | 4,false => some (some ⟨false,true,0⟩)
  | 4,true => some (some ⟨false,false,4⟩)
  | 5,false => some (some (match v with | .b => ⟨true,false,3⟩ | _ => ⟨false,false,2⟩))
  | 5,true => some (some ⟨true,false,if v = .c then 5 else 1⟩)
  | _,_ => none

def zero : List Bool := [false,false,false,false]
def one : List Bool := [true,true,true,false]
def two : List Bool := [false,true,true,true]
def short : List Bool := [true,true,true]
def ones : List Bool := [true,true,true,true]
def D := [zero,one,two]
def T := [[],short]
def carryTime (v : Variant) : Nat := if v = .c then 8 else 6
def oneTime (v : Variant) : Nat := match v with | .a => 11 | .b => 9 | .c => 13

theorem carry (v : Variant) (L R : List Bool) :
    run0 (table v) (carryTime v) ⟨1,false::L,[true,true,true]++R⟩ =
      some ⟨1,R.headD false::(ones++L),R.tail⟩ := by cases v <;> rfl

theorem enter (v : Variant) (r : List Bool) :
    run0 (table v) 2 ⟨4,[false],false::r⟩ =
      some ⟨1,r.headD false::[true,false],r.tail⟩ := by cases v <;> rfl

theorem mid_zero (v : Variant) (L R : List Bool) :
    run0 (table v) 5 ⟨1,false::L,zero.tail++R⟩ = some ⟨4,L,one++R⟩ := by cases v <;> rfl

theorem mid_one (v : Variant) (L R : List Bool) :
    run0 (table v) (oneTime v) ⟨1,true::true::L,one.tail++R⟩ = some ⟨4,true::L,two++R⟩ := by cases v <;> rfl

theorem mid_short (v : Variant) (L : List Bool) :
    run0 (table v) (oneTime v) ⟨1,true::true::L,short.tail⟩ = some ⟨4,true::L,two⟩ := by cases v <;> rfl

theorem mid_nil (v : Variant) (L : List Bool) :
    run0 (table v) 5 ⟨1,false::L,[]⟩ = some ⟨4,L,short⟩ := by cases v <;> rfl

theorem left_block (v : Variant) (L R : List Bool) :
    run0 (table v) 4 ⟨4,ones++L,R⟩ = some ⟨4,L,zero++R⟩ := by cases v <;> rfl

theorem left_last (v : Variant) (R : List Bool) :
    run0 (table v) 1 ⟨4,[true,false],R⟩ = some ⟨4,[false],false::R⟩ := by cases v <;> rfl

theorem post (v : Variant) (n : Nat) (R : List Bool) :
    run0 (table v) (4*n+1) ⟨4,rep ones n++[true,false],R⟩ =
      some ⟨4,[false],false::(rep zero n++R)⟩ := by
  have h := sweepL (table v) 4 [] [] ones zero 4 (left_block v) n [true,false] R
  exact join0 h (left_last v _)

/-- Ternary digits have four-cell payloads; a leading zero separates
E from the first payload. The final payload 1 may omit its last zero. -/
theorem closed (v : Variant) {r : List Bool} (hr : Code D T r) :
    ∃ k r', 0 < k ∧ Code D T r' ∧ run0 (table v) k ⟨4,[false],false::r⟩ =
      some ⟨4,[false],false::r'⟩ := by
  obtain ⟨n,s,he,hs⟩ := split (d:=two) hr
  subst r
  have hscan := scan (table v) 1 false [true,true,true] ones (carryTime v) (carry v) n [true,false] s
  have pre := join0 (enter v (rep two n++s)) hscan
  have pref (R : List Bool) (hR : Code D T R) := code_prefix (d:=zero) (by decide : zero ∈ D) hR n
  have ho (R : List Bool) : run0 (table v) (oneTime v)
      ⟨1,true::(rep ones n++[true,false]),one.tail++R⟩ =
      some ⟨4,rep ones n++[true,false],two++R⟩ := by
    cases n <;> exact mid_one v _ R
  have hshort : run0 (table v) (oneTime v)
      ⟨1,true::(rep ones n++[true,false]),short.tail⟩ =
      some ⟨4,rep ones n++[true,false],two⟩ := by
    cases n <;> exact mid_short v _
  rcases hs with ht | ⟨a,R,ha,hn,hR,rfl⟩
  · simp only [T,List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl|rfl
    · exact ⟨2+carryTime v*n+5+(4*n+1),rep zero n++short,by omega,
        pref _ (Code.terminal (by decide)), join0 (join0 pre (mid_nil v _)) (post v n _)⟩
    · exact ⟨2+carryTime v*n+oneTime v+(4*n+1),rep zero n++two,by omega,
        pref _ (Code.cons (by decide : two ∈ D) (Code.terminal (by decide : [] ∈ T))),
        join0 (join0 pre hshort) (post v n _)⟩
  · simp only [D,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact ⟨2+carryTime v*n+5+(4*n+1),rep zero n++(one++R),by omega,
        pref _ (Code.cons (by decide : one ∈ D) hR),join0 (join0 pre (mid_zero v _ R)) (post v n _)⟩
    · exact ⟨2+carryTime v*n+oneTime v+(4*n+1),rep zero n++(two++R),by omega,
        pref _ (Code.cons (by decide : two ∈ D) hR),join0 (join0 pre (ho R)) (post v n _)⟩
    · exact False.elim (hn rfl)

def Inv (z : Z0) : Prop := ∃ r, Code D T r ∧ z = ⟨4,[false],false::r⟩

theorem entry (v : Variant) : run0 (table v) (10+oneTime v) ⟨0,[],[]⟩ =
    some ⟨4,[false],false::two⟩ := by cases v <;> rfl

theorem never (v : Variant) (m : Machine) (hm : compatible (table v) m) : NeverHalts m := by
  apply never_of_closed (table v) Inv _ _ m hm
  · exact ⟨10+oneTime v,_,⟨two,Code.cons (by decide : two ∈ D) (Code.terminal (by decide : [] ∈ T)),rfl⟩,entry v⟩
  · intro z hz
    obtain ⟨r,hr,rfl⟩ := hz
    obtain ⟨k,r',hk,hr',he⟩ := closed v hr
    exact ⟨k,_,hk,⟨r',hr',rfl⟩,he⟩

#print axioms closed
#print axioms never
end BB6.Agent4Raw56LE0RA.Counter6337
