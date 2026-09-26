(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: used_globals_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9d8abb9da880.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma used_globals_eq :
  forall p pm,
    used_globals p pm =
    PrimIter.iterate workset IS.t (iter_step pm) (initial_workset p).
Proof.
  reflexivity.
Qed.

End CoqLoad_9d8abb9da880.
