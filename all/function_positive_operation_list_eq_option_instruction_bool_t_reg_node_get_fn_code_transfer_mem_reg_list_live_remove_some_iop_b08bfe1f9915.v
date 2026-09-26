(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_transfer_iop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b08bfe1f9915.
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
Lemma derived_transfer_iop:
  forall f pc after op args res s,
    ((f.(fn_code)) ! pc) = Some (Iop op args res s) ->
    transfer f pc after =
      if Regset.mem res after
      then reg_list_live args (reg_dead res after)
      else after.
Proof.
  intros f pc after op args res s H.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_b08bfe1f9915.
