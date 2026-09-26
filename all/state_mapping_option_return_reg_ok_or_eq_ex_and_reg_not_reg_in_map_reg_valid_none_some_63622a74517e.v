(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: return_reg_ok_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_63622a74517e.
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
Lemma return_reg_ok_inv :
  forall s map orr,
    return_reg_ok s map orr ->
    orr = None \/
    exists r, orr = Some r /\ ~ reg_in_map map r /\ reg_valid r s.
Proof.
  intros s map orr H.
  inversion H; subst.
  - left. reflexivity.
  - right. exists r. repeat split; auto.
Qed.

End CoqLoad_63622a74517e.
