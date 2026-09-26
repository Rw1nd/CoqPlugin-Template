(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: global_defined_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f26bfec5fa69.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma global_defined_none :
  forall p pm id,
    pm!id = None ->
    global_defined p pm id = ident_eq id (prog_main p).
Proof.
  intros p pm id H.
  unfold global_defined.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_f26bfec5fa69.
