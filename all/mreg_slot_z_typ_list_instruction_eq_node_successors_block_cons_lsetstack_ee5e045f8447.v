(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_successors_block_Lsetstack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ee5e045f8447.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_successors_block_Lsetstack:
  forall src sl ofs ty bb,
    successors_block (Lsetstack src sl ofs ty :: bb) = successors_block bb.
Proof.
  reflexivity.
Qed.

End CoqLoad_ee5e045f8447.
