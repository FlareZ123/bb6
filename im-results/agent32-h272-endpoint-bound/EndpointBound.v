(** Endpoint-only cost envelope for the H272 halt-only checker.
    Against upstream bb6-fast @ 3b96086164e96262122e230006869938cc01b294.
    This module is a proof-source candidate, not yet compiled. *)
From Coq Require Import ZArith Lia.
From BusyCoq Require Import Individual62.
From BB6 Require Import Rules Map Cert.
From BF Require Import HCore.
Local Open Scope Z_scope.

Lemma step_sum_grows a b a1 b1 r :
  Map.inv a b -> aStep a b = Some (a1,b1,r) ->
  a+b+3 <= a1+b1.
Proof.
  intros (Ha2 & Ha6 & Hb1) H.
  unfold aStep in H.
  destruct (Z.eqb_spec b (a+3)) as [|N1]. { discriminate. }
  destruct (Z.ltb_spec (a+3) b) as [L1|L1].
  { apply some3 in H. destruct H as (<- & <- & <-). lia. }
  destruct (Z.eqb_spec b 1) as [|N2].
  { subst b. destruct (Z.eqb_spec (a mod 4) 2);
    apply some3 in H; destruct H as (<- & <- & <-); lia. }
  destruct (Z.eqb_spec b 3) as [|N3].
  { subst b. destruct (Z.eqb_spec (a mod 4) 2);
    apply some3 in H; destruct H as (<- & <- & <-); lia. }
  destruct (Z.eqb_spec (b mod 2) 1) as [O|O].
  { destruct (Z.eqb_spec b (a+1)) as [N4|N4].
    { apply some3 in H. destruct H as (<- & <- & <-). lia. }
    destruct (Z.eqb_spec ((a-b+5) mod 4) 2);
    apply some3 in H; destruct H as (<- & <- & <-); lia. }
  destruct (Z.eqb_spec ((a-b) mod 4) 2);
  apply some3 in H; destruct H as (<- & <- & <-); lia.
Qed.

Definition potential (a b : Z) := (a+b+40)*(a+b+40)*(a+b+40).

Lemma cube_gap x y :
  0 <= x -> x+3 <= y -> 9*(x*x) <= y*y*y-x*x*x.
Proof.
  intros Hx Hy.
  assert (Hd : 0 <= y-x-3) by lia.
  assert (He : 0 <= y-x) by lia.
  assert (Hy0 : 0 <= y) by lia.
  assert (Hxx : 0 <= x*x) by nia.
  assert (Hyy : 0 <= y*y) by nia.
  assert (Hyx : 0 <= y*x) by (apply Z.mul_nonneg_nonneg; lia).
  assert (H1 : 0 <= (y-x-3)*(y*y+y*x+x*x)).
  { apply Z.mul_nonneg_nonneg; lia. }
  assert (H2 : 0 <= (y-x)*(y+2*x)).
  { apply Z.mul_nonneg_nonneg; lia. }
  nia.
Qed.

Lemma step_cost_potential a b a1 b1 r :
  Map.inv a b -> aStep a b = Some (a1,b1,r) ->
  Z.abs r <= potential a1 b1 - potential a b.
Proof.
  intros Hi H.
  pose proof (step_sum_grows _ _ _ _ _ Hi H) as Hg.
  destruct (step_bound _ _ _ _ _ Hi H) as [_ Hr].
  destruct Hi as (_ & Ha & Hb).
  pose proof (cube_gap (a+b+40) (a1+b1+40) ltac:(lia) ltac:(lia)) as Hc.
  unfold potential. lia.
Qed.

Lemma reach_cost_potential a b a1 b1 n r :
  Reach a b a1 b1 n r -> Map.inv a b ->
  Z.abs r <= potential a1 b1 - potential a b.
Proof.
  induction 1 as [a b|a b a1 b1 r a2 b2 n s Hs Hr IH]; intros Hi.
  { cbn. lia. }
  pose proof (aStep_inv _ _ _ _ _ Hi Hs) as Hi1.
  pose proof (step_cost_potential _ _ _ _ _ Hi Hs) as H1.
  specialize (IH Hi1).
  pose proof (Z.abs_triangle r s) as H2.
  lia.
Qed.

Definition endpoint_a : Z := 1083197534374707740536733690.

(** Only Rch is required; n and r remain existential and uncomputed.
    Apply to the external proof/Final.v theorem orbit, not XFinalProof. *)
Theorem bounded_halt_of_endpoint :
  Rch 6 1 endpoint_a (endpoint_a+3) ->
  exists st, halts_in tm c0 st /\ Z.of_nat st + 2 < 2^270.
Proof.
  intros (n & r & HR).
  assert (Hi : Map.inv 6 1) by (unfold Map.inv; split; [reflexivity|lia]).
  pose proof (reach_cost_potential _ _ _ _ _ _ HR Hi) as HC.
  destruct (halts_of_Reach _ _ _ HR) as (st & Hhalt & Hcount).
  exists st. split; [exact Hhalt|].
  change (Z.abs r <= 10167471771750260487752921488116754045645901284707285563141109100543804259147112144) in HC.
  apply Z.abs_le in HC.
  change (6 * Z.of_nat st =
    2346633796950892314361218859327170112423208507962032338 + r +
    7039901390852676943083656623475806781007350626428911826) in Hcount.
  change (Z.of_nat st + 2 <
    1897137590064188545819787018382342682267975428761855001222473056385648716020711424).
  lia.
Qed.

Print Assumptions reach_cost_potential.
Print Assumptions bounded_halt_of_endpoint.
