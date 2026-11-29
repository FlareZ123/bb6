import SweepPumping
import Raw133MacroStack
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6Coverage.Agent1Raw133OneRf
open BB6Coverage.Agent31Pump BB6.Agent1MacroStack

def p : PartialMachine
  | (0,false) => some (some ⟨true,true,1⟩)
  | (0,true) => some (some ⟨true,false,3⟩)
  | (1,false) => some (some ⟨true,true,2⟩)
  | (1,true) => some (some ⟨false,false,1⟩)
  | (2,false) => some (some ⟨false,true,3⟩)
  | (3,false) => some (some ⟨true,false,4⟩)
  | (3,true) => some (some ⟨true,true,5⟩)
  | (4,false) => some (some ⟨false,true,3⟩)
  | (4,true) => some (some ⟨true,true,1⟩)
  | (5,false) => some (some ⟨true,false,0⟩)
  | (5,true) => some (some ⟨false,true,0⟩)
  | _ => none

def cfg (L R : List Bool) : Z0 := ⟨2,false::L,R⟩
def Good (c : Cert) (L R : List Bool) : Prop :=
  L.headD false = true ∧ Safe c 0 L R

theorem first : run0 p 2 ⟨0,[],[]⟩ = some (cfg [true,true] []) := by rfl

/-- The F0 route enters B1, with its entire left run still intact. -/
theorem preB (L R : List Bool) (hl : L.headD false = true)
    (hb : R.tail.headD false = false) :
    ∃ n, 0 < n ∧ run0 p n (cfg L R) =
      some ⟨1,true::L,true::true::R.tail.tail⟩ := by
  cases L with
  | nil => simp at hl
  | cons b L =>
    cases b with
    | false => simp at hl
    | true =>
      cases R with
      | nil => exact ⟨8,by decide,rfl⟩
      | cons a R =>
        cases R with
        | nil =>
          cases a
          · exact ⟨8,by decide,rfl⟩
          · exact ⟨6,by decide,rfl⟩
        | cons b R =>
          cases b with
          | true => simp at hb
          | false =>
            cases a
            · exact ⟨8,by decide,rfl⟩
            · exact ⟨6,by decide,rfl⟩

/-- The three remaining local returns are valid for arbitrary untouched tails. -/
theorem local2 (L R : List Bool) (hb : R.tail.headD false = true)
    (hc : R.tail.tail.headD false = true) :
    ∃ n, 0 < n ∧ run0 p n (cfg L R) =
      some (cfg (true::L) (false::true::R.tail.tail.tail)) := by
  cases R with
  | nil => simp at hb
  | cons a R =>
    cases R with
    | nil => simp at hb
    | cons b R =>
      cases b with
      | false => simp at hb
      | true =>
        cases R with
        | nil => simp at hc
        | cons c R =>
          cases c with
          | false => simp at hc
          | true =>
            cases a
            · exact ⟨11,by decide,rfl⟩
            · exact ⟨9,by decide,rfl⟩

theorem local3 (L R : List Bool) (hb : R.tail.headD false = true)
    (hc : R.tail.tail.headD false = false)
    (hd : R.tail.tail.tail.headD false = true) :
    ∃ n, 0 < n ∧ run0 p n (cfg L R) =
      some (cfg (true::true::false::L) (false::R.tail.tail.tail.tail)) := by
  cases R with
  | nil => simp at hb
  | cons a R =>
    cases R with
    | nil => simp at hb
    | cons b R =>
      cases b with
      | false => simp at hb
      | true =>
        cases R with
        | nil => simp at hd
        | cons c R =>
          cases c with
          | true => simp at hc
          | false =>
            cases R with
            | nil => simp at hd
            | cons d R =>
              cases d with
              | false => simp at hd
              | true =>
                cases a
                · exact ⟨9,by decide,rfl⟩
                · exact ⟨7,by decide,rfl⟩

theorem local4 (L R : List Bool) (hb : R.tail.headD false = true)
    (hc : R.tail.tail.headD false = false)
    (hd : R.tail.tail.tail.headD false = false)
    (he : R.tail.tail.tail.tail.headD false = false) :
    ∃ n, 0 < n ∧ run0 p n (cfg L R) =
      some (cfg (true::true::false::true::false::L) R.tail.tail.tail.tail.tail) := by
  cases R with
  | nil => simp at hb
  | cons a R =>
    cases R with
    | nil => simp at hb
    | cons b R =>
      cases b with
      | false => simp at hb
      | true =>
        cases R with
        | nil =>
          cases a
          · exact ⟨7,by decide,rfl⟩
          · exact ⟨5,by decide,rfl⟩
        | cons c R =>
          cases c with
          | true => simp at hc
          | false =>
            cases R with
            | nil =>
              cases a
              · exact ⟨7,by decide,rfl⟩
              · exact ⟨5,by decide,rfl⟩
            | cons d R =>
              cases d with
              | true => simp at hd
              | false =>
                cases R with
                | nil =>
                  cases a
                  · exact ⟨7,by decide,rfl⟩
                  · exact ⟨5,by decide,rfl⟩
                | cons e R =>
                  cases e with
                  | true => simp at he
                  | false =>
                    cases a
                    · exact ⟨7,by decide,rfl⟩
                    · exact ⟨5,by decide,rfl⟩

/-- An arbitrary finite B1 sweep corresponds exactly to control states 4,20,5. -/
theorem sweep {c : Cert} (hc : check c = true) (L R : List Bool)
    (h : Safe c 4 L R) :
    ∃ n T S, 0 < n ∧ Good c T S ∧
      run0 p n ⟨1,true::L,R⟩ = some (cfg T S) := by
  induction L generalizing R with
  | nil =>
    have hp : Safe c 5 [] R := popL hc (by decide) rfl h
    have hs : Safe c 0 [true] R := pushL hc (by decide) rfl hp
    exact ⟨2,[true],R,by decide,⟨rfl,hs⟩,rfl⟩
  | cons b L ih =>
    cases b with
    | false =>
      have hp : Safe c 5 L R := popL hc (by decide) rfl h
      have hs : Safe c 0 (true::L) R := pushL hc (by decide) rfl hp
      exact ⟨2,true::L,R,by decide,⟨rfl,hs⟩,rfl⟩
    | true =>
      have hp : Safe c 20 L R := popL hc (by decide) rfl h
      have hs : Safe c 4 L (false::R) := pushR hc (by decide) rfl hp
      obtain ⟨n,T,S,hn,hg,hr⟩ := ih (false::R) hs
      have hstep : run0 p 1 ⟨1,true::true::L,R⟩ =
          some ⟨1,true::L,false::R⟩ := by rfl
      exact ⟨1+n,T,S,by omega,hg,join0 hstep hr⟩

/-- A checked macro invariant implies a positive primitive C-to-C return.
    The only route which could read C1 is rejected at abstract control 9. -/
theorem progress {c : Cert} (hc : check c = true) (L R : List Bool)
    (h : Good c L R) :
    ∃ n T S, 0 < n ∧ Good c T S ∧
      run0 p n (cfg L R) = some (cfg T S) := by
  have h1 : Safe c 1 L R.tail := by
    have H := popR hc (by decide : 0 < 21) (rfl : code 0 = .popR 1 1) h.2
    simpa using H
  have h2 := popR hc (by decide : 1 < 21) (rfl : code 1 = .popR 2 6) h1
  cases hb : R.tail.headD false with
  | false =>
    have h2' : Safe c 2 L R.tail.tail := by rw [hb] at h2; exact h2
    have h3 : Safe c 3 L (true::R.tail.tail) := pushR hc (by decide) rfl h2'
    have h4 : Safe c 4 L (true::true::R.tail.tail) := pushR hc (by decide) rfl h3
    obtain ⟨n,hn,hr⟩ := preB L R h.1 hb
    obtain ⟨m,T,S,hm,hg,hs⟩ := sweep hc L (true::true::R.tail.tail) h4
    exact ⟨n+m,T,S,by omega,hg,join0 hr hs⟩
  | true =>
    have h6 : Safe c 6 L R.tail.tail := by rw [hb] at h2; exact h2
    have h7 := popR hc (by decide : 6 < 21) (rfl : code 6 = .popR 7 10) h6
    cases hd : R.tail.tail.headD false with
    | true =>
      have h10 : Safe c 10 L R.tail.tail.tail := by rw [hd] at h7; exact h7
      have h11 : Safe c 11 L (true::R.tail.tail.tail) := pushR hc (by decide) rfl h10
      have h12 : Safe c 12 L (false::true::R.tail.tail.tail) := pushR hc (by decide) rfl h11
      have h0 : Safe c 0 (true::L) (false::true::R.tail.tail.tail) := pushL hc (by decide) rfl h12
      obtain ⟨n,hn,hr⟩ := local2 L R hb hd
      exact ⟨n,true::L,false::true::R.tail.tail.tail,hn,⟨rfl,h0⟩,hr⟩
    | false =>
      have h7' : Safe c 7 L R.tail.tail.tail := by rw [hd] at h7; exact h7
      have h8 := popR hc (by decide : 7 < 21) (rfl : code 7 = .popR 8 13) h7'
      cases he : R.tail.tail.tail.headD false with
      | true =>
        have h13 : Safe c 13 L R.tail.tail.tail.tail := by rw [he] at h8; exact h8
        have h14 : Safe c 14 L (false::R.tail.tail.tail.tail) := pushR hc (by decide) rfl h13
        have h18 : Safe c 18 (false::L) (false::R.tail.tail.tail.tail) := pushL hc (by decide) rfl h14
        have h19 : Safe c 19 (true::false::L) (false::R.tail.tail.tail.tail) := pushL hc (by decide) rfl h18
        have h0 : Safe c 0 (true::true::false::L) (false::R.tail.tail.tail.tail) := pushL hc (by decide) rfl h19
        obtain ⟨n,hn,hr⟩ := local3 L R hb hd he
        exact ⟨n,true::true::false::L,false::R.tail.tail.tail.tail,hn,⟨rfl,h0⟩,hr⟩
      | false =>
        have h8' : Safe c 8 L R.tail.tail.tail.tail := by rw [he] at h8; exact h8
        have h9 := popR hc (by decide : 8 < 21) (rfl : code 8 = .popR 15 9) h8'
        cases hf : R.tail.tail.tail.tail.headD false with
        | true =>
          have h9' : Safe c 9 L R.tail.tail.tail.tail.tail := by rw [hf] at h9; exact h9
          exact False.elim (noReject hc h9')
        | false =>
          have h15 : Safe c 15 L R.tail.tail.tail.tail.tail := by rw [hf] at h9; exact h9
          have h16 : Safe c 16 (false::L) R.tail.tail.tail.tail.tail := pushL hc (by decide) rfl h15
          have h17 : Safe c 17 (true::false::L) R.tail.tail.tail.tail.tail := pushL hc (by decide) rfl h16
          have h18 : Safe c 18 (false::true::false::L) R.tail.tail.tail.tail.tail := pushL hc (by decide) rfl h17
          have h19 : Safe c 19 (true::false::true::false::L) R.tail.tail.tail.tail.tail := pushL hc (by decide) rfl h18
          have h0 : Safe c 0 (true::true::false::true::false::L) R.tail.tail.tail.tail.tail := pushL hc (by decide) rfl h19
          obtain ⟨n,hn,hr⟩ := local4 L R hb hd he hf
          exact ⟨n,true::true::false::true::false::L,R.tail.tail.tail.tail.tail,hn,⟨rfl,h0⟩,hr⟩

theorem arbitrarilyLong {c : Cert} (hc : check c = true) (n : Nat) :
    ∃ t L R, n ≤ t ∧ Good c L R ∧ run0 p t ⟨0,[],[]⟩ = some (cfg L R) := by
  induction n with
  | zero => exact ⟨2,[true,true],[],by decide,⟨rfl,BB6.Agent1MacroStack.start hc⟩,first⟩
  | succ n ih =>
    obtain ⟨t,L,R,ht,hg,hr⟩ := ih
    obtain ⟨u,T,S,hu,hs,hm⟩ := progress hc L R hg
    exact ⟨t+u,T,S,by omega,hs,join0 hr hm⟩

#print axioms progress
#print axioms arbitrarilyLong
end BB6Coverage.Agent1Raw133OneRf
