(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: add_workset_todo_absent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bf9f896d74ba.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma add_workset_todo_absent :
  forall w id,
    IS.mem id (w_seen w) = false ->
    w_todo (add_workset id w) = id :: w_todo w.
Proof.
  intros w id H.
  unfold add_workset.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_bf9f896d74ba.
