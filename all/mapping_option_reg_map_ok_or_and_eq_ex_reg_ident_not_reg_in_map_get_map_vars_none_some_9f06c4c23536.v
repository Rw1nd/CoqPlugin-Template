(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: reg_map_ok_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9f06c4c23536.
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
Lemma reg_map_ok_inv :
  forall map rd dst,
    reg_map_ok map rd dst ->
    (dst = None /\ ~ reg_in_map map rd) \/
    (exists id, dst = Some id /\ map.(map_vars) ! id = Some rd).
Proof.
  intros map rd dst H.
  inversion H; subst.
  - left. split; auto.
  - right. exists id. split; auto.
Qed.

End CoqLoad_9f06c4c23536.
