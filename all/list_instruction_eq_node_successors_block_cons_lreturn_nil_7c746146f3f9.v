(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_successors_block_Lreturn
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7c746146f3f9.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_successors_block_Lreturn:
  forall bb,
    successors_block (Lreturn :: bb) = nil.
Proof.
  reflexivity.
Qed.

End CoqLoad_7c746146f3f9.
