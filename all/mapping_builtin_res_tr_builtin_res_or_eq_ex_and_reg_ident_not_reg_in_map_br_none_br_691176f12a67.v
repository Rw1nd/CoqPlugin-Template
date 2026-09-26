(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_builtin_res_none_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_691176f12a67.
From compcert Require Import Coqlib.

From compcert Require Import Errors.

From compcert Require Import Maps.

From compcert Require Import AST.

From compcert Require Import Integers.

From compcert Require Import Switch.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import CminorSel.

From compcert Require Import RTL.

From compcert Require Import RTLgenspec.

From compcert Require Import RTLgen.

Fixpoint exprlist_length (el: exprlist) : nat :=
  match el with
  | Enil => O
  | Econs _ tl => S (exprlist_length tl)
  end.


(* Extracted target lemma. *)
Lemma tr_builtin_res_none_inv :
  forall map res,
    tr_builtin_res map BR_none res ->
    res = BR_none \/ exists r, res = BR r /\ ~ reg_in_map map r.
Proof.
  intros map res H.
  inversion H; subst.
  - left. reflexivity.
  - right. exists r. split; auto.
Qed.

End CoqLoad_691176f12a67.
