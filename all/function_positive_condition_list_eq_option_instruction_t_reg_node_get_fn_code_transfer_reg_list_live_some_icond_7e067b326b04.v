(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_transfer_icond
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7e067b326b04.
From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import RTL.

From compcert Require Import Kildall.

From compcert Require Import Liveness.


(* Extracted target lemma. *)
Lemma derived_transfer_icond:
  forall f pc after cond args ifso ifnot,
    ((f.(fn_code)) ! pc) = Some (Icond cond args ifso ifnot) ->
    transfer f pc after = reg_list_live args after.
Proof.
  intros f pc after cond args ifso ifnot H.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_7e067b326b04.
