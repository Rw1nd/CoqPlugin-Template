(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: addlist_workset_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_86de855c8583.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma addlist_workset_nil :
  forall w,
    addlist_workset nil w = w.
Proof.
  reflexivity.
Qed.

End CoqLoad_86de855c8583.
