(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: addlist_workset_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f6dd23bf27d5.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma addlist_workset_cons :
  forall id l w,
    addlist_workset (id :: l) w = addlist_workset l (add_workset id w).
Proof.
  reflexivity.
Qed.

End CoqLoad_f6dd23bf27d5.
