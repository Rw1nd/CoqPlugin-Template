(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_transfer_inop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0cb2c7eb804e.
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
Lemma derived_transfer_inop:
  forall f pc after s,
    ((f.(fn_code)) ! pc) = Some (Inop s) ->
    transfer f pc after = after.
Proof.
  intros f pc after s H.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_0cb2c7eb804e.
