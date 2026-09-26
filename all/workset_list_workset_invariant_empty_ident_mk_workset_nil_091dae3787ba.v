(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: empty_workset_invariant
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_091dae3787ba.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma empty_workset_invariant :
  workset_invariant {| w_seen := IS.empty; w_todo := nil |}.
Proof.
  intros id H.
  inversion H.
Qed.

End CoqLoad_091dae3787ba.
