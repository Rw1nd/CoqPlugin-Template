(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_transfer_ijumptable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9b050e1e480d.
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
Lemma derived_transfer_ijumptable:
  forall f pc after arg tbl,
    ((f.(fn_code)) ! pc) = Some (Ijumptable arg tbl) ->
    transfer f pc after = reg_live arg after.
Proof.
  intros f pc after arg tbl H.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_9b050e1e480d.
