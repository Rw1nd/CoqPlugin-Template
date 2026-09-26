(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_destroyed_by_getstack_incoming
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dfd06a75b379.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_destroyed_by_getstack_incoming:
  destroyed_by_getstack Incoming = temp_for_parent_frame :: nil.
Proof.
  reflexivity.
Qed.

End CoqLoad_dfd06a75b379.
