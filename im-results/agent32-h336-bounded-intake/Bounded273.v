(** Candidate adapter for upstream bb6-holdout-2/kernel, revision
    8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b.
    Not compiled here. Reuses the existing chain proof; no native replay.
    Ordinary transitions exclude the undefined halt query. *)
From BusyCoq Require Import Individual62.
From H Require Import Rules273 Kernel273.
From Coq Require Import Lia ZArith Uint63.
Open Scope nat_scope.
Open Scope list.

Module Bounded273.
Notation "c -->> n / c'" := (c -[ tm ]->> n / c') (at level 40, n at next level).

Definition size (s : nat*nat*nat) :=
  match s with (a,b,c) => a+2*b+c end.
Definition budget (x:nat) := 32*(x+1)*(x+1).
Definition breaching x y K := exists n, x -->> n / y /\ n <= K.
Definition bhalting x K := exists n ch, x -->> n / ch /\ halted tm ch /\ n <= K.

Lemma drain_count k a b r :
  Lf (k+a) b {{C}}> [1]^^(3*k) *> r -->> (4*k*(b+k)+5*k) / Lf a (2*k+b) {{C}}> r.
Proof.
  revert b. induction k; intros b.
  - apply ms_refl. reflexivity.
  - replace (3*S k) with (S (S (S (3*k)))) by lia.
    replace (2*S k+b) with (2*k+S(S b)) by lia.
    eapply ms_eq.
    + eapply ms_app. { apply (R_drain (k+a) b ([1]^^(3*k) *> r)). }
      apply IHk.
    + nia.
Qed.

Lemma tail_bound a b rr : rr<3 -> b>=1 -> (b>=2 \/ rr>=1 \/ a=O) ->
  breaching (A a b rr) (A (2*b+2*rr+1) 1 (a+1))
    (a*(4*b+9)+6*b+24).
Proof.
  intros Hr Hb Hc. unfold A, breaching.
  replace (a+1) with (S a) by lia.
  destruct rr as [|[|[|rr]]]; [| | | lia].
  - destruct b as [|[|b]]; [lia| |].
    + destruct Hc as [Hc|[Hc|Hc]]; [lia|lia|subst a].
      eexists. split.
      * unfold Lf. cbn [lpow app Str_app].
        repeat (try solve [apply ms_refl; reflexivity]; cstep).
      * lia.
    + replace (2*S (S b)+2*O+1) with (2*b+5) by lia.
      pose proof (R_c0 a b (const 0)) as H. rewrite <- c0u in H.
      eexists. split; [exact H|nia].
  - destruct b as [|b]; [lia|].
    replace (2*S b+2*(S O)+1) with (2*b+5) by lia.
    pose proof (R_c1 a b (const 0)) as H. rewrite <- !c0u in H.
    eexists. split; [exact H|nia].
  - destruct b as [|b]; [lia|].
    destruct a as [|a].
    + replace (2*S b+2*(S (S O))+1) with (2*b+7) by lia.
      pose proof (R_c2_zero b (const 0)) as H. rewrite <- !c0u in H.
      eexists. split; [exact H|nia].
    + replace (2*S b+2*(S (S O))+1) with (2*(S b)+5) by lia.
      pose proof (R_c2_step a b (const 0)) as H. rewrite <- !c0u in H.
      pose proof (R_c0 a (S b) (1 >> const 0)) as H2. rewrite ones1 in H2.
      eexists. split.
      * eapply ms_app; [exact H|exact H2].
      * nia.
Qed.

Lemma halt3_bound b r :
  bhalting (Lf 0 b {{C}}> 1 >> 1 >> 1 >> 0 >> 0 >> r) (8*b+27).
Proof.
  unfold bhalting. change (Lf 0 b) with ([0;1]^^b *> const 0).
  do 2 eexists. split.
  - eapply ms_app. { do 5 cstep. apply (SC b). }
    rewrite p01.
    eapply ms_app. { do 3 cstep. apply (SA (S (S b)) (1 >> const 0) (0 >> 0 >> r)). }
    cbn [lpow app Str_app]. do 4 cstep. rewrite p1c.
    eapply ms_app. { apply (SE (S (S (S b))) (const 0)). }
    cstep. constructor.
  - split; [reflexivity|lia].
Qed.

Lemma halt4_bound b r :
  bhalting (Lf 0 b {{C}}> 1 >> 1 >> 1 >> 1 >> 0 >> 0 >> 0 >> r) (8*b+33).
Proof.
  unfold bhalting. change (Lf 0 b) with ([0;1]^^b *> const 0).
  do 2 eexists. split.
  - eapply ms_app. { do 5 cstep. apply (SC b). }
    rewrite p01.
    eapply ms_app. { do 3 cstep. apply (SA (S (S b)) (1 >> const 0) (1 >> 0 >> 0 >> 0 >> r)). }
    cbn [lpow app Str_app]. do 8 cstep. rewrite p1c.
    eapply ms_app. { apply (SE (S (S (S (S b)))) (const 0)). }
    cstep. constructor.
  - split; [reflexivity|lia].
Qed.

Lemma low_arith k a b B X :
  k<=X -> b+k<=X -> a<=X -> B<=X ->
  4*k*(b+k)+5*k + (a*(4*B+9)+6*B+24) <= budget X.
Proof.
  intros. unfold budget.
  assert (k*(b+k)<=X*X) by (apply Nat.mul_le_mono; lia).
  assert (a*(4*B+9)<=X*(4*X+9)) by (apply Nat.mul_le_mono; lia).
  nia.
Qed.
Lemma high_arith k b B X :
  1<=X -> k<=X -> b+k<=X -> B<=X ->
  4*k*(b+k)+5*k+8*B+33 <= budget X.
Proof.
  intros. unfold budget.
  assert (k*(b+k)<=X*X) by (apply Nat.mul_le_mono; lia).
  nia.
Qed.

Lemma lo_bound k a b rr : rr<3 -> b>=1 ->
  (2*k+b>=2 \/ rr>=1 \/ a=O) ->
  breaching (A (k+a) b (3*k+rr)) (A (4*k+2*b+2*rr+1) 1 (a+1))
    (budget (size (k+a,b,3*k+rr))).
Proof.
  intros Hr Hb Hc.
  pose proof (drain_count k a b ([1]^^rr *> const 0)) as Hd.
  assert (Hda : A (k+a) b (3*k+rr) -->> (4*k*(b+k)+5*k) / A a (2*k+b) rr).
  { unfold A. rewrite <- padd. exact Hd. }
  destruct (tail_bound a (2*k+b) rr Hr ltac:(lia) Hc) as [m [Hm Hmb]].
  replace (4*k+2*b+2*rr+1) with (2*(2*k+b)+2*rr+1) by lia.
  exists (4*k*(b+k)+5*k+m). split.
  - eapply ms_app; eauto.
  - cbn [size]. eapply Nat.le_trans.
    + apply Nat.add_le_mono_l. exact Hmb.
    + apply low_arith; lia.
Qed.

Lemma hi_bound a b d :
  breaching (A a b (3*a+(5+d))) (A (4*a+2*b+4) 2 d)
    (budget (size (a,b,3*a+(5+d)))).
Proof.
  pose proof (drain_count a 0 b ([1]^^5 *> [1]^^d *> const 0)) as Hd.
  replace (a+O) with a in Hd by lia.
  replace (4*a+2*b+4) with (2*(2*a+b)+4) by lia.
  exists (4*a*(b+a)+5*a+(6*(2*a+b)+25)). split.
  - eapply ms_app.
    + unfold A. rewrite <- !padd. exact Hd.
    + exact (R_reset (2*a+b) ([1]^^d *> const 0)).
  - cbn [size]. eapply Nat.le_trans.
    + apply Nat.add_le_mono_l. lia.
    + apply high_arith; lia.
Qed.

Lemma step_bound s s' : inv s -> step273 s = Some s' ->
  breaching (cfg s) (cfg s') (budget (size s)).
Proof.
  destruct s as [[a b] c]. destruct s' as [[a' b'] c'].
  cbn [step273 inv cfg]. intros Hi H.
  destruct (Nat.ltb c (3*a+3)) eqn:E1.
  - apply Nat.ltb_lt in E1. injection H; intros Hc' Hb' Ha'; clear H.
    destruct (dm3 c) as [Hc Hr]. revert Hc Hr Hc' Ha'.
    generalize (d3 c) (m3 c). intros k rr Hc Hr Hc' Ha'.
    assert (Hk:k<=a) by lia.
    destruct (Nat.le_exists_sub k a Hk) as [a0 [Ha _]].
    assert (Ea:a'=4*k+2*b+2*rr+1) by lia.
    assert (Ec:c'=a0+1) by lia.
    clear Ha' Hc'. subst a' b' c' c a.
    replace (a0+k) with (k+a0) by lia.
    apply lo_bound; lia.
  - apply Nat.ltb_ge in E1.
    destruct (Nat.ltb c (3*a+5)) eqn:E2; [discriminate|].
    apply Nat.ltb_ge in E2.
    injection H; intros Hc' Hb' Ha'; clear H.
    destruct (Nat.le_exists_sub (3*a+5) c E2) as [d [Hd _]].
    assert (Ea:a'=4*a+2*b+4) by lia.
    assert (Ec:c'=d) by lia.
    replace c with (3*a+(5+d)) by lia.
    clear Ha' Hc'. subst a' b' c'.
    apply hi_bound.
Qed.

Lemma stop_bound s : step273 s = None -> bhalting (cfg s) (budget (size s)).
Proof.
  destruct s as [[a b] c]. cbn [step273 cfg]. intros H.
  destruct (Nat.ltb c (3*a+3)) eqn:E1; [discriminate|].
  destruct (Nat.ltb c (3*a+5)) eqn:E2; [|discriminate].
  apply Nat.ltb_ge in E1. apply Nat.ltb_lt in E2.
  assert (Hc:c=3*a+3 \/ c=3*a+4) by lia.
  destruct Hc as [->| ->].
  - pose proof (drain_count a 0 b ([1]^^3 *> const 0)) as Hd.
    replace (a+O) with a in Hd by lia.
    cbn [lpow app Str_app] in Hd. rewrite <- !c0u in Hd.
    destruct (halt3_bound (2*a+b) (const 0)) as [m [ch [Hm [HH HB]]]].
    exists (4*a*(b+a)+5*a+m), ch. split.
    + eapply ms_app; [unfold A; rewrite <- padd; exact Hd|exact Hm].
    + split; [exact HH|]. cbn [size].
      eapply Nat.le_trans; [apply Nat.add_le_mono_l; lia|apply high_arith; lia].
  - pose proof (drain_count a 0 b ([1]^^4 *> const 0)) as Hd.
    replace (a+O) with a in Hd by lia.
    cbn [lpow app Str_app] in Hd. rewrite <- !c0u in Hd.
    destruct (halt4_bound (2*a+b) (const 0)) as [m [ch [Hm [HH HB]]]].
    exists (4*a*(b+a)+5*a+m), ch. split.
    + eapply ms_app; [unfold A; rewrite <- padd; exact Hd|exact Hm].
    + split; [exact HH|]. cbn [size].
      eapply Nat.le_trans; [apply Nat.add_le_mono_l; lia|apply high_arith; lia].
Qed.

Lemma size_step s s' : step273 s = Some s' ->
  size s+3 <= size s' /\ size s'<=size s+6.
Proof.
  destruct s as [[a b] c], s' as [[a' b'] c'].
  cbn [step273 size]. intros H.
  destruct (Nat.ltb c (3*a+3)) eqn:E1.
  - apply Nat.ltb_lt in E1.
    destruct (dm3 c) as [Hd Hr].
    assert (d3 c <= a) by lia.
    inversion H; subst; lia.
  - apply Nat.ltb_ge in E1.
    destruct (Nat.ltb c (3*a+5)) eqn:E2; [discriminate|].
    apply Nat.ltb_ge in E2. inversion H; subst; lia.
Qed.

Lemma live_growth N s t : iter N s=Some t ->
  size s+3*N <= size t.
Proof.
  revert s. induction N; intros s H; cbn [iter] in H.
  - inversion H; lia.
  - destruct (step273 s) as [s'|] eqn:E; [|discriminate].
    pose proof (size_step s s' E). specialize (IHN s' H). lia.
Qed.

Lemma budget_mono x y : x<=y -> budget x<=budget y.
Proof. intro H. unfold budget. repeat apply Nat.mul_le_mono; lia. Qed.

Lemma orbit_bound N s M : inv s -> iter N s=None ->
  size s+6*N<=M -> bhalting (cfg s) (N*budget M).
Proof.
  revert s. induction N; intros s Hi H Hsize; cbn [iter] in H; [discriminate|].
  destruct (step273 s) as [s'|] eqn:E.
  - destruct (step_bound s s' Hi E) as [n [Hn Hnb]].
    pose proof (size_step s s' E) as [_ Hg].
    destruct (IHN s' (inv_step s s' Hi E) H ltac:(lia)) as [m [ch [Hm [HH HB]]]].
    exists (n+m), ch. split; [eapply ms_app; eauto|].
    split; [exact HH|].
    pose proof (budget_mono (size s) M ltac:(lia)).
    rewrite Nat.mul_succ_l. lia.
  - destruct (stop_bound s E) as [m [ch [Hm [HH HB]]]].
    exists m,ch. repeat split; try assumption.
    pose proof (budget_mono (size s) M ltac:(lia)).
    rewrite Nat.mul_succ_l. lia.
Qed.

(* This part consumes the already checked chain, not a new orbit evaluation. *)
Lemma size_D a b c : Z.of_nat (size (D a b c)) = X a b c.
Proof.
  unfold D, X, size.
  rewrite Nat2Z.inj_add, Nat2Z.inj_add, Nat2Z.inj_mul.
  repeat rewrite Z2Nat.id by (pose proof (bnd a); pose proof (bnd b); pose proof (bnd c); lia).
  reflexivity.
Qed.

Lemma chain_bounded a b c : chain a b c ->
  exists N, iter N (D a b c)=None /\ (X a b c + 3*Z.of_nat N < L)%Z.
Proof.
  induction 1 as [p a b c H|p a b c a' b' c' H _ [N [HN HB]]].
  - exists (Pos.to_nat p). split; [exact (job_halt_iter _ _ _ _ H)|].
    destruct H as [Hcap _]. apply Z.ltb_lt in Hcap.
    pose proof (bnd a). pose proof (bnd b). pose proof (bnd c).
    unfold X in *. lia.
  - pose proof (job_ok_iter _ _ _ _ _ _ _ H) as Hj.
    pose proof (live_growth (Pos.to_nat p) _ _ Hj) as Hg.
    apply Nat2Z.inj_le in Hg. rewrite Nat2Z.inj_add, Nat2Z.inj_mul, !size_D in Hg.
    exists (Pos.to_nat p+N). split.
    + rewrite iter_add, Hj. exact HN.
    + rewrite Nat2Z.inj_add. lia.
Qed.

(* The abstract numerical result avoids reducing huge Peano naturals. *)
Theorem chain_raw_bound M : chain i0 i1 i0 ->
  (2*L <= Z.of_nat M)%Z ->
  exists n ch, c0 -->> n / ch /\ halted tm ch /\
    (Z.of_nat n <= 2 + L*32*(Z.of_nat M+1)*(Z.of_nat M+1))%Z.
Proof.
  intros H HM. destruct (chain_bounded _ _ _ H) as [N [HN HB]].
  change (iter N (0,1,0)=None) in HN.
  change (2+3*Z.of_nat N<L)%Z in HB.
  assert (HS: size (0,1,0)+6*N<=M).
  { apply Nat2Z.inj_le. rewrite Nat2Z.inj_add, Nat2Z.inj_mul. cbn [size]. lia. }
  assert (HI: inv (0,1,0)) by (cbn [inv]; right; split; [reflexivity|right; reflexivity]).
  destruct (orbit_bound N _ M HI HN HS) as [m [ch [Hm [HH Hmb]]]].
  assert (Hstart: c0 -->> 2 / A 0 1 0).
  { unfold A, Lf, c0, tape0. cbn [lpow app Str_app].
    do 2 cstep. apply ms_refl. reflexivity. }
  exists (2+m),ch. split.
  - eapply ms_app; [exact Hstart|exact Hm].
  - split; [exact HH|].
    apply Nat2Z.inj_le in Hmb.
    unfold budget in Hmb. repeat rewrite Nat2Z.inj_mul in Hmb.
    repeat rewrite Nat2Z.inj_add in Hmb.
    rewrite Nat2Z.inj_add.
    assert (0 <= Z.of_nat M)%Z by lia.
    assert (Z.of_nat N <= L)%Z by lia.
    assert (Z.of_nat N * 32 * (Z.of_nat M+1)*(Z.of_nat M+1)
      <= L*32*(Z.of_nat M+1)*(Z.of_nat M+1))%Z.
    { repeat apply Z.mul_le_mono_nonneg_r; lia. }
    nia.
Qed.
Theorem chain_score_bound : chain i0 i1 i0 ->
  exists n ch, c0 -->> n / ch /\ halted tm ch /\ (Z.of_nat n+2 < 2^193)%Z.
Proof.
  intros H.
  assert (HM: Z.of_nat (Z.to_nat (2*L)) = (2*L)%Z).
  { apply Z2Nat.id. unfold L. lia. }
  destruct (chain_raw_bound (Z.to_nat (2*L)) H ltac:(rewrite HM; lia))
    as [n [ch [Hn [HH HB]]]].
  exists n,ch. split; [exact Hn|]. split; [exact HH|].
  rewrite HM in HB.
  assert (2 + L*32*(2*L+1)*(2*L+1)+2 < 2^193)%Z by (unfold L; vm_compute; reflexivity).
  lia.
Qed.
Print Assumptions chain_score_bound.
End Bounded273.
