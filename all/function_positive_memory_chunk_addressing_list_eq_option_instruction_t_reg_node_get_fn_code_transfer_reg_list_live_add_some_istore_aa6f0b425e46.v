(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_transfer_istore
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_aa6f0b425e46.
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
Lemma derived_transfer_istore:
  forall f pc after chunk addr args src s,
    ((f.(fn_code)) ! pc) = Some (Istore chunk addr args src s) ->
    transfer f pc after = reg_list_live args (reg_live src after).
Proof.
  intros f pc after chunk addr args src s H.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_aa6f0b425e46.
