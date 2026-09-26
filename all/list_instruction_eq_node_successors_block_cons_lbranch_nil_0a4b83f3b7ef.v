(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_successors_block_Lbranch
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0a4b83f3b7ef.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_successors_block_Lbranch:
  forall pc bb,
    successors_block (Lbranch pc :: bb) = pc :: nil.
Proof.
  reflexivity.
Qed.

End CoqLoad_0a4b83f3b7ef.
