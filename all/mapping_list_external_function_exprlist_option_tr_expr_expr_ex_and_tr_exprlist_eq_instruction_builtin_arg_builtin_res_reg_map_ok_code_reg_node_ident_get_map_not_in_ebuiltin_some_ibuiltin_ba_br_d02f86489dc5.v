(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_expr_Ebuiltin_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d02f86489dc5.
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
Lemma tr_expr_Ebuiltin_inv :
  forall c map pr ef al ns nd rd dst,
    tr_expr c map pr (Ebuiltin ef al) ns nd rd dst ->
    exists n1 rl,
      tr_exprlist c map pr al ns n1 rl /\
      c ! n1 = Some (Ibuiltin ef (List.map (@BA reg) rl) (BR rd) nd) /\
      reg_map_ok map rd dst /\
      ~ In rd pr.
Proof.
  intros c map pr ef al ns nd rd dst H.
  inversion H; subst.
  exists n1, rl.
  repeat split; auto.
Qed.

End CoqLoad_d02f86489dc5.
