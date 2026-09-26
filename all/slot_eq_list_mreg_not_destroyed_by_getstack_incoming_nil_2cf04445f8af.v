(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_destroyed_by_getstack_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2cf04445f8af.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_destroyed_by_getstack_other:
  forall s,
    s <> Incoming ->
    destroyed_by_getstack s = nil.
Proof.
  intros s H.
  destruct s; simpl; auto; contradiction.
Qed.

End CoqLoad_2cf04445f8af.
