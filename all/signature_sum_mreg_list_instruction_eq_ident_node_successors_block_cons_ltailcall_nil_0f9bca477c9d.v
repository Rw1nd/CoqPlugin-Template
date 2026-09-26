(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_successors_block_Ltailcall
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0f9bca477c9d.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_successors_block_Ltailcall:
  forall sg ros bb,
    successors_block (Ltailcall sg ros :: bb) = nil.
Proof.
  reflexivity.
Qed.

End CoqLoad_0f9bca477c9d.
