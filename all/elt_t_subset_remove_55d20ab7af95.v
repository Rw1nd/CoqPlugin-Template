(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_reg_dead_subset
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_55d20ab7af95.
From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import RTL.

From compcert Require Import Kildall.

From compcert Require Import Liveness.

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


(* Extracted target lemma. *)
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

End CoqLoad_55d20ab7af95.
