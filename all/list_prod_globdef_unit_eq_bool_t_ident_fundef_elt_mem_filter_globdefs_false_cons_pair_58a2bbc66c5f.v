(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: filter_globdefs_skip_head
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_58a2bbc66c5f.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma filter_globdefs_skip_head :
  forall used accu defs id gd,
    IS.mem id used = false ->
    filter_globdefs used accu ((id, gd) :: defs) =
    filter_globdefs used accu defs.
Proof.
  intros used accu defs id gd H.
  simpl.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_58a2bbc66c5f.
