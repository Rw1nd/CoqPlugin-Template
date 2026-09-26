(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: global_defined_none_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_133ef9c12f94.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma global_defined_none_false :
  forall p pm id,
    pm!id = None ->
    proj_sumbool (ident_eq id (prog_main p)) = false ->
    global_defined p pm id = false.
Proof.
  intros p pm id Hnone Heq.
  unfold global_defined.
  rewrite Hnone.
  rewrite Heq.
  reflexivity.
Qed.

End CoqLoad_133ef9c12f94.
