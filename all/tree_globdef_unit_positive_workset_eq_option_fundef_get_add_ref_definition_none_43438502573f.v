(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: add_ref_definition_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_43438502573f.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma add_ref_definition_none :
  forall pm id w,
    pm!id = None ->
    add_ref_definition pm id w = w.
Proof.
  intros pm id w H.
  unfold add_ref_definition.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_43438502573f.
