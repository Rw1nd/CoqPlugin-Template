(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_successors_block_Lcond
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_13ef3d485ac1.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_successors_block_Lcond:
  forall cond args s1 s2 bb,
    successors_block (Lcond cond args s1 s2 :: bb) = s1 :: s2 :: nil.
Proof.
  reflexivity.
Qed.

End CoqLoad_13ef3d485ac1.
