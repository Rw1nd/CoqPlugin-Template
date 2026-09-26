(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_transfer_no_code
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_03631f1179c7.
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
Lemma derived_transfer_no_code:
  forall f pc after,
    ((f.(fn_code)) ! pc) = None ->
    transfer f pc after = Regset.empty.
Proof.
  intros f pc after H.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_03631f1179c7.
