import Q0PlusCore

namespace BB429Q0Macro.RankBarrier
open BB429Q0Macro
set_option maxHeartbeats 8000000

/-- A strict k-step past, a 2k-step future, and one further valid step. -/
def CrossPlus (a b k : Nat) : Prop :=
  ∃ (w v z : List Digit) (p y Y P2 Y2 P3 Y3 : Nat),
    w.length=k ∧ v.length=k ∧ z.length=k ∧ 0<y ∧ 3*y<p ∧
    Trace w p y (a*16^k+b) Y ∧ Trace v (a*16^k+b) Y P2 Y2 ∧
    Trace z P2 Y2 P3 Y3 ∧ (∃ d, num d P3 Y3 %16=0)

theorem hasCrossPlus_complete {a b k : Nat} (hk : 0<k) (h : CrossPlus a b k) : hasCrossPlus a b k=true := by
  obtain ⟨w,v,z,p,y,Y,P2,Y2,P3,Y3,hw,hv,hz,hy,hc,ht,hs,hs2,d,hd⟩ := h
  have hP : ((a*16^k+b : Nat):Int)=(a:Int)*M w+b := by
    simp [M,hw,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  obtain ⟨e,he,hY⟩ := near_power ht hy hc hP
  have hY' : Y=a*Dn w+e := by rw [←Dn_cast] at hY; exact_mod_cast hY
  have hs' : Trace v (a*16^(w++[]).length+b) (a*Dn (w++[])+e) P2 Y2 := by
    simpa [hw,←hY'] using hs
  obtain ⟨q,f,hcarry,hq,hf⟩ := carry_of_trace a b e w v [] P2 Y2 (by omega) hs'
  simp [hw] at hq hf
  have hs2' : Trace z (a*16^(v++[]).length+q) (a*Dn (v++[])+f) P3 Y3 := by
    simpa [hv,←hq,←hf] using hs2
  obtain ⟨Q,F,hcarry2,hQ,hF⟩ := carry_of_trace a q f v z [] P3 Y3 (by omega) hs2'
  simp [hv] at hQ hF
  obtain ⟨hp,hform⟩ := trace_formula ht
  have hp' : ((a*16^k+b : Nat):Int)=(p:Int)+L w := by exact_mod_cast hp
  have hy' : (y:Int)=M w*e-b*D w-E w := by grind
  have hcone : cone a b e w := by
    unfold cone
    constructor <;> omega
  apply hasCrossPlus_of_carry hw (by omega) hcone hcarry hcarry2
  cases z with
  | nil => simp at hz; omega
  | cons r tail =>
    have hd' : carryNum a Q F r d%16=0 := (rolling_div_iff a Q F r d tail).mp (by simpa [hQ,hF,hz] using hd)
    simp only [List.head?_cons,nextPossible]
    apply List.any_eq_true.mpr
    exact ⟨d,mem_digits d,by simp [hd']⟩

def barrierPlus (a k : Nat) : Bool := (List.range 6).all fun b => !(hasCrossPlus a b k)

theorem barrierPlus_sound {a b k : Nat} (hk : 0<k) (hb : b<6) (h : barrierPlus a k=true) : ¬ CrossPlus a b k := by
  intro hc
  have ht := List.all_eq_true.mp h b (List.mem_range.mpr hb)
  simp [hasCrossPlus_complete hk hc] at ht

private theorem trace_nonempty_next {w p y P Y} (h : Trace w p y P Y) (hw : 0<w.length) :
    ∃ d, num d p y%16=0 := by
  cases h with
  | nil => simp at hw
  | cons d hd ht => exact ⟨d,hd⟩

/-- A plus barrier needs only six additional rank units of future room. -/
theorem path_barrier_of_noCrossPlus {a k m p y : Nat} (hb : ∀ b, b<6 → ¬ CrossPlus a b k)
    (hy : 0<y) (hc : 3*y<p) (hl : p+6*k≤a*16^k)
    (hh : a*16^k+11+12*k≤p+3*m) : ¬ Path m p y := by
  intro hp
  obtain ⟨w,P,Y,hw,ht⟩ := trace_of_path hp
  have hr := trace_rank ht
  obtain ⟨i,q,e,hi,hq,hq',hpre,hpost⟩ := rank_cross ht (a*16^k) (by omega) (by omega)
  have hlen : (w.take i).length=i := by simp [Nat.min_eq_left hi]
  have hlen2 : (w.drop i).length=m-i := by simp [hw]
  have hr1 := trace_rank hpre
  have hr2 := trace_rank hpost
  have hk : k≤i := by omega
  have hk2 : 2*k+1≤m-i := by omega
  obtain ⟨r,s,hpre1,hpre2⟩ := trace_split hpre (i-k)
  obtain ⟨q2,e2,hpost1,hpost2⟩ := trace_split hpost k
  obtain ⟨q3,e3,hpost3,hpost4⟩ := trace_split hpost2 k
  obtain ⟨hs,hstrict⟩ := trace_strict hpre1 hy hc
  let b := q-a*16^k
  have hb' : b<6 := by dsimp [b]; omega
  have hqeq : q=a*16^k+b := by dsimp [b]; omega
  have hn := trace_nonempty_next hpost4 (by simp; omega)
  apply hb b hb'
  refine ⟨(w.take i).drop (i-k),(w.drop i).take k,((w.drop i).drop k).take k,
    r,s,e,q2,e2,q3,e3,?_,?_,?_,hs,hstrict,?_,?_,hpost3,hn⟩
  · simp [hlen]; omega
  · simp [hlen2,Nat.min_eq_left (show k≤m-i by omega)]
  · simp; omega
  · rwa [←hqeq]
  · rwa [←hqeq]

theorem q0_plus_barrier {Reach : Nat→Nat→Prop} (src : Source Reach)
    {a k u n x y : Nat} (hk : 0<k) (hb : barrierPlus a k=true)
    (hl : 24*u+22+6*k≤a*16^k)
    (hh : a*16^k+11+12*k≤48*u+37)
    (hn : n=23+32*u) (hx : x+24*u+19=13*2^n) (hy : y+13=2*x) :
    ¬ Reach x y := by
  intro h
  have hp := q0_path src u n x y hn hx hy h
  exact path_barrier_of_noCrossPlus (fun _ h => barrierPlus_sound hk h hb) (by omega) (by omega) hl (by omega) hp

#print axioms hasCrossPlus_complete
#print axioms barrierPlus_sound
#print axioms path_barrier_of_noCrossPlus
#print axioms q0_plus_barrier
end BB429Q0Macro.RankBarrier
