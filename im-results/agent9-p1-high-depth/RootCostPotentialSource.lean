import RestartWallSource

open BB6.Agent1Quarter
open BB6.Agent47P1
open BB6.Agent43HighDepthRestart
open BB6.Agent9RestartWallTelescoping
open BB6.Agent9RestartWallSource

namespace BB6.Agent9RootCostPotentialSource

private theorem n_le_two_pow (n : Nat) : n ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hpos : 0 < 2^n := by positivity
      calc
        n+1 ≤ 2^n+1 := Nat.add_le_add_right ih 1
        _ ≤ 2^n+2^n := by omega
        _ = 2^(n+1) := by rw [Nat.pow_succ]; omega

private theorem root_mass (n : Nat) (hn : 14 ≤ n) :
    (14*2^n-2*n-16)+3+2*n+13 = 14*2^n := by
  have hnpow : n ≤ 2^n := n_le_two_pow n
  have hpow14 : 2^14 ≤ 2^n := by
    calc
      2^14 = 2^14*1 := by simp
      _ ≤ 2^14*2^(n-14) :=
        Nat.mul_le_mul_left (2^14) (by positivity)
      _ = 2^(14+(n-14)) := by rw [Nat.pow_add]
      _ = 2^n := by congr 1 <;> omega
  have hbound : 2*n+16 ≤ 14*2^n := by
    nlinarith [hnpow, hpow14]
  omega

/-- The sum of the positive edge costs in an authentic OddCone trace is
    exactly its source cost parameter. -/
theorem oddCone_cost_trace
    {b0 d0 b d m : Nat}
    (h : OddCone b0 d0 b d m) :
    totalCost ((oddConeDepths h).map Nat.succ) = m := by
  induction h with
  | root =>
      simp [oddConeDepths, totalCost]
  | parent b d m t k c hpre hb hb4 hd hi hk hc ih =>
      simp only [oddConeDepths, List.map_append]
      rw [totalCost_append_singleton, ih]
      omega

/-- Every authentic root OddCone history is a RestartWalk from the original
    root coordinate x=d-1=2. This transports the one-edge potential through
    the complete source history, not merely through a suffix after a deep edge. -/
theorem oddCone_root_restartWalk
    (n b d m : Nat) (hn : 14 ≤ n)
    (h : OddCone (14*2^n-2*n-16) 3 b d m) :
    RestartWalk (2^n) n 2 0
      ((oddConeDepths h).map Nat.succ) (d-1) := by
  induction h with
  | root =>
      simpa [oddConeDepths] using
        (RestartWalk.nil 2 0 :
          RestartWalk (2^n) n 2 0 [] 2)
  | parent b d m t k c hpre hb hb4 hd hi hk hc ih =>
      have hmass0 :=
        odd_cone_mass (14*2^n-2*n-16) 3 b d m hpre
      have hroot := root_mass n hn
      have hmass : b+d+2*m+2*n+13 = 14*2^n := by omega
      have hsource :=
        (inverseAt_iff_power_mass b d t k c (by omega) hb4 hd).mp hi
      have hpower := hsource.1
      have hInv2 : 2*d+b+6 = 2^(t+1)*(c+3) := by
        calc
          2*d+b+6 = 2*(d+b/2+3) := by omega
          _ = 2*(2^t*(c+3)) := by rw [hpower]
          _ = 2^(t+1)*(c+3) := by rw [Nat.pow_succ]; ac_rfl
      have hstep := source_edge_recurrence
        (2^n) n b d m t c hmass hInv2 (by omega)
      have hcost := oddCone_cost_trace hpre
      have hstep' :
          (d-1)+14*2^n =
            2^(t+1)*(c+3) +
              2*(n+3+totalCost ((oddConeDepths hpre).map Nat.succ)) := by
        rw [hcost]
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep
      have hwalk := restart_walk_snoc
        (P:=2^n) (c:=n) (x0:=2) (s:=0)
        (es:=(oddConeDepths hpre).map Nat.succ)
        (x:=d-1) (e:=t+1) (x':=c+3) ih hstep'
      simpa [oddConeDepths, List.map_append] using hwalk

/-- Exact global root-cost identity for every source OddCone history that
    reaches the P1 affine wall. The start-cost sums range over the entire
    root-to-wall path, including all edges before the last deep restart. -/
theorem source_oddCone_wall_root_cost_identity
    (n b d m : Nat) (hn : 14 ≤ n)
    (h : OddCone (14*2^n-2*n-16) 3 b d m)
    (hwall : b+4*m+4*n+20 = 12*2^n) :
    1 + 2^n*(7*weightS 0 ((oddConeDepths h).map Nat.succ)) =
      2^n*2^m + 2^m*(m+n+3) +
        (n+3)*weightS 0 ((oddConeDepths h).map Nat.succ) +
        weightT 0 ((oddConeDepths h).map Nat.succ) := by
  let es := (oddConeDepths h).map Nat.succ
  have hwalk := oddCone_root_restartWalk n b d m hn h
  have hcost := oddCone_cost_trace h
  have hmass0 := odd_cone_mass (14*2^n-2*n-16) 3 b d m h
  have hroot := root_mass n hn
  have hmass : b+d+2*m+2*n+13 = 14*2^n := by omega
  have hend := source_wall_endpoint (2^n) n b d m hmass hwall
  have hwallWalk :
      d-1 = 2*2^n+2*totalCost es+2*n+6 := by
    rw [hcost]
    omega
  have hid := restart_wall_identity_additive
    (2^n) n 1 (d-1) m es hwalk hcost hwallWalk
  simpa [es, hcost] using hid

/-- Once the total source cost is at least n, the root-cost identity fixes
    the complete weighted start-cost sum modulo 2^n. -/
theorem source_oddCone_wall_root_cost_mod
    (n b d m : Nat) (hn : 14 ≤ n) (hmn : n ≤ m)
    (h : OddCone (14*2^n-2*n-16) 3 b d m)
    (hwall : b+4*m+4*n+20 = 12*2^n) :
    ((n+3)*weightS 0 ((oddConeDepths h).map Nat.succ) +
      weightT 0 ((oddConeDepths h).map Nat.succ)) % 2^n = 1 := by
  let es := (oddConeDepths h).map Nat.succ
  have hid := source_oddCone_wall_root_cost_identity n b d m hn h hwall
  have hdiv : 2^n ∣ 2^m*(m+n+3) := by
    obtain ⟨q,hq⟩ := Nat.pow_dvd_pow 2 hmn
    refine ⟨q*(m+n+3), ?_⟩
    rw [hq]
    ring
  have hpowmod : (2^m*(m+n+3)) % 2^n = 0 :=
    Nat.mod_eq_zero_of_dvd hdiv
  have hPgt : 1 < 2^n := by
    exact Nat.one_lt_pow (by decide : 1 < 2) (by omega)
  have hmod := congrArg (fun z : Nat => z % 2^n) hid
  have hresult :
      1 = ((n+3)*weightS 0 es + weightT 0 es) % 2^n := by
    simpa [Nat.add_mod, Nat.mul_mod, hpowmod, hPgt] using hmod
  simpa [es] using hresult.symm

#print axioms source_oddCone_wall_root_cost_identity
#print axioms source_oddCone_wall_root_cost_mod

end BB6.Agent9RootCostPotentialSource
