(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: global_defined_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_69bce5d309f3.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma global_defined_some :
  forall p pm id gd,
    pm ! id = Some gd ->
    global_defined p pm id = true.
Proof.
  intros p pm id gd H.
  unfold global_defined.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_69bce5d309f3.
