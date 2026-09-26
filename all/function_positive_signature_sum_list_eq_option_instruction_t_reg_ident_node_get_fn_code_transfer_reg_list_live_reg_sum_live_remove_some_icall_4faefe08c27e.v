(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_transfer_icall
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4faefe08c27e.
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
Lemma derived_transfer_icall:
  forall f pc after sg ros args res s,
    ((f.(fn_code)) ! pc) = Some (Icall sg ros args res s) ->
    transfer f pc after =
      reg_list_live args (reg_sum_live ros (reg_dead res after)).
Proof.
  intros f pc after sg ros args res s H.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_4faefe08c27e.
