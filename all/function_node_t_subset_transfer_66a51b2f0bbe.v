(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_transfer_monotone
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_66a51b2f0bbe.
From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import RTL.

From compcert Require Import Kildall.

From compcert Require Import Liveness.

Lemma derived_reg_list_live_spec:
  forall rl lv r,
    Regset.In r (reg_list_live rl lv) <-> List.In r rl \/ Regset.In r lv.
Proof.
  induction rl as [| a rl IH]; intros lv r; simpl.
  - tauto.
  - rewrite (IH (reg_live a lv) r).
    change (Regset.In r (reg_live a lv)) with (Regset.In r (Regset.add a lv)).
    split; intros H.
    + destruct H as [Hin_rl | Hin_add].
      * left. simpl. right. exact Hin_rl.
      * destruct (Regset.E.eq_dec r a) as [HrEq | HrNeq].
        -- subst r. left. simpl. left. reflexivity.
        -- right.
           eapply (Regset.add_3 (x:=a) (y:=r) (s:=lv)).
           ++ intro H'.
              apply HrNeq. symmetry. exact H'.
           ++ exact Hin_add.
    + destruct H as [Hin_a_rl | Hin_lv].
      * simpl in Hin_a_rl.
        destruct Hin_a_rl as [HrEq | Hin_rl].
        -- subst r. right. apply Regset.add_1. reflexivity.
        -- left. exact Hin_rl.
      * right. apply Regset.add_2. exact Hin_lv.
Qed.

Lemma derived_reg_list_dead_spec:
  forall rl lv r,
    Regset.In r (reg_list_dead rl lv) <-> Regset.In r lv /\ ~ List.In r rl.
Proof.
  induction rl as [| a rl IH]; intros lv r; simpl.
  - tauto.
  - rewrite (IH (reg_dead a lv) r).
    change (Regset.In r (reg_dead a lv)) with (Regset.In r (Regset.remove a lv)).
    split; intros H.
    + destruct H as [Hin_remove Hnotinrl].
      split.
      * eapply (Regset.remove_3 (x:=a) (y:=r) (s:=lv)) in Hin_remove; exact Hin_remove.
      * intro Hin_list.
        destruct Hin_list as [HrEq | Hin_rl'].
        { subst r.
          exfalso.
          pose proof (Regset.remove_1 (x:=a) (y:=a) (s:=lv) (eq_refl : Regset.E.eq a a)) as Hcontra.
          exact (Hcontra Hin_remove). }
        { exact (Hnotinrl Hin_rl'). }
    + destruct H as [Hin_lv Hnotin_a_rl].
      split.
      * assert (~ Regset.E.eq a r) as Hneq.
        { intro Heq.
          apply Hnotin_a_rl. left.
          exact Heq. }
        apply (Regset.remove_2 (x:=a) (y:=r) (s:=lv) Hneq Hin_lv).
      * intro Hin_rl'.
        apply Hnotin_a_rl. right. exact Hin_rl'.
Qed.

Lemma derived_reg_list_live_incl:
  forall rl lv,
    Regset.Subset lv (reg_list_live rl lv).
Proof.
  intros rl lv r H.
  apply derived_reg_list_live_spec.
  right; exact H.
Qed.

Lemma derived_reg_list_live_subset:
  forall rl lv1 lv2,
    Regset.Subset lv1 lv2 ->
    Regset.Subset (reg_list_live rl lv1) (reg_list_live rl lv2).
Proof.
  intros rl lv1 lv2 Hsub r H.
  apply derived_reg_list_live_spec in H.
  apply derived_reg_list_live_spec.
  destruct H as [H | H].
  - left; exact H.
  - right; apply Hsub; exact H.
Qed.

Lemma derived_reg_list_dead_subset:
  forall rl lv1 lv2,
    Regset.Subset lv1 lv2 ->
    Regset.Subset (reg_list_dead rl lv1) (reg_list_dead rl lv2).
Proof.
  intros rl lv1 lv2 Hsub r H.
  apply derived_reg_list_dead_spec in H.
  apply derived_reg_list_dead_spec.
  destruct H as [H1 H2].
  split.
  - apply Hsub; exact H1.
  - exact H2.
Qed.

Lemma derived_reg_live_subset:
  forall r lv1 lv2,
    Regset.Subset lv1 lv2 ->
    Regset.Subset (reg_live r lv1) (reg_live r lv2).
Proof.
  intros r lv1 lv2 Hsub.
  change (reg_live r lv1) with (reg_list_live (r :: nil) lv1).
  change (reg_live r lv2) with (reg_list_live (r :: nil) lv2).
  apply derived_reg_list_live_subset.
  exact Hsub.
Qed.

Lemma derived_reg_dead_subset:
  forall r lv1 lv2,
    Regset.Subset lv1 lv2 ->
    Regset.Subset (reg_dead r lv1) (reg_dead r lv2).
Proof.
  intros r lv1 lv2 Hsub.
  change (reg_dead r lv1) with (reg_list_dead (r :: nil) lv1).
  change (reg_dead r lv2) with (reg_list_dead (r :: nil) lv2).
  apply derived_reg_list_dead_subset.
  exact Hsub.
Qed.

Lemma derived_reg_sum_live_subset:
  forall ros lv1 lv2,
    Regset.Subset lv1 lv2 ->
    Regset.Subset (reg_sum_live ros lv1) (reg_sum_live ros lv2).
Proof.
  intros ros lv1 lv2 Hsub.
  destruct ros as [r|id]; simpl.
  - apply derived_reg_live_subset; exact Hsub.
  - exact Hsub.
Qed.

Lemma derived_regset_mem_false_not_in:
  forall r s,
    Regset.mem r s = false ->
    ~ Regset.In r s.
Proof.
  intros r s Hmem Hin.
  apply Regset.mem_1 in Hin.
  rewrite Hmem in Hin.
  discriminate.
Qed.

Lemma derived_regset_mem_true_mono:
  forall r s1 s2,
    Regset.Subset s1 s2 ->
    Regset.mem r s1 = true ->
    Regset.mem r s2 = true.
Proof.
  intros r s1 s2 Hsub Hmem.
  apply Regset.mem_1.
  apply Hsub.
  apply Regset.mem_2.
  exact Hmem.
Qed.

Lemma derived_reg_dead_superset_if_not_mem:
  forall r s1 s2,
    Regset.Subset s1 s2 ->
    Regset.mem r s1 = false ->
    Regset.Subset s1 (reg_dead r s2).
Proof.
  intros r s1 s2 Hsub Hmem x Hin.
  change (reg_dead r s2) with (reg_list_dead (r :: nil) s2).
  apply derived_reg_list_dead_spec.
  split.
  - apply Hsub. exact Hin.
  - simpl. intro Hcontra.
    destruct Hcontra as [Heq | Hfalse].
    + subst x.
      apply derived_regset_mem_false_not_in in Hmem.
      contradiction.
    + contradiction.
Qed.


(* Extracted target lemma. *)
Lemma derived_transfer_monotone:
  forall f pc after1 after2,
    Regset.Subset after1 after2 ->
    Regset.Subset (transfer f pc after1) (transfer f pc after2).
Proof.
  intros f pc after1 after2 Hsub.
  unfold transfer.
  destruct (((f.(fn_code)) ! pc)) as [i|] eqn:Hcode.
  - destruct i as
      [s
      | op args res s
      | chunk addr args dst s
      | chunk addr args src s
      | sg ros args res s
      | sg ros args
      | ef args res s
      | cond args ifso ifnot
      | arg tbl
      | optarg]; simpl.
    + exact Hsub.
    + destruct (Regset.mem res after1) eqn:Hm1;
      destruct (Regset.mem res after2) eqn:Hm2; simpl.
      * apply derived_reg_list_live_subset.
        apply derived_reg_dead_subset.
        exact Hsub.
      * exfalso.
        pose proof (derived_regset_mem_true_mono res after1 after2 Hsub Hm1) as Hm.
        rewrite Hm2 in Hm.
        discriminate.
      * intros x Hx.
        pose proof (derived_reg_dead_superset_if_not_mem res after1 after2 Hsub Hm1 x Hx) as Hrd.
        pose proof (derived_reg_list_live_incl args (reg_dead res after2)) as Hincl.
        apply Hincl.
        exact Hrd.
      * exact Hsub.
    + destruct (Regset.mem dst after1) eqn:Hm1;
      destruct (Regset.mem dst after2) eqn:Hm2; simpl.
      * apply derived_reg_list_live_subset.
        apply derived_reg_dead_subset.
        exact Hsub.
      * exfalso.
        pose proof (derived_regset_mem_true_mono dst after1 after2 Hsub Hm1) as Hm.
        rewrite Hm2 in Hm.
        discriminate.
      * intros x Hx.
        pose proof (derived_reg_dead_superset_if_not_mem dst after1 after2 Hsub Hm1 x Hx) as Hrd.
        pose proof (derived_reg_list_live_incl args (reg_dead dst after2)) as Hincl.
        apply Hincl.
        exact Hrd.
      * exact Hsub.
    + apply derived_reg_list_live_subset.
      apply derived_reg_live_subset.
      exact Hsub.
    + apply derived_reg_list_live_subset.
      apply derived_reg_sum_live_subset.
      apply derived_reg_dead_subset.
      exact Hsub.
    + exact (fun x Hx => Hx).
    + apply derived_reg_list_live_subset.
      apply derived_reg_list_dead_subset.
      exact Hsub.
    + apply derived_reg_list_live_subset.
      exact Hsub.
    + apply derived_reg_live_subset.
      exact Hsub.
    + exact (fun x Hx => Hx).
  - exact (fun x Hx => Hx).
Qed.

End CoqLoad_66a51b2f0bbe.
