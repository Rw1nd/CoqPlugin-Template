(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_reg_option_live_subset
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_03ec48b50e80.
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


(* Extracted target lemma. *)
Lemma derived_reg_option_live_subset:
  forall opt lv1 lv2,
    Regset.Subset lv1 lv2 ->
    Regset.Subset (reg_option_live opt lv1) (reg_option_live opt lv2).
Proof.
  intros opt lv1 lv2 Hsub.
  destruct opt as [r|]; simpl.
  - apply derived_reg_live_subset; exact Hsub.
  - exact Hsub.
Qed.

End CoqLoad_03ec48b50e80.
