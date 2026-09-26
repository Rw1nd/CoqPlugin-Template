(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_transfer_iload
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_96b68b7e2084.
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
Lemma derived_transfer_iload:
  forall f pc after chunk addr args dst s,
    ((f.(fn_code)) ! pc) = Some (Iload chunk addr args dst s) ->
    transfer f pc after =
      if Regset.mem dst after
      then reg_list_live args (reg_dead dst after)
      else after.
Proof.
  intros f pc after chunk addr args dst s H.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_96b68b7e2084.
