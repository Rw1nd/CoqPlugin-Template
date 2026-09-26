(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: add_workset_absent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5d12c339c541.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma add_workset_absent :
  forall w id,
    IS.mem id (w_seen w) = false ->
    add_workset id w =
    {| w_seen := IS.add id (w_seen w); w_todo := id :: w_todo w |}.
Proof.
  intros w id H.
  unfold add_workset.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_5d12c339c541.
