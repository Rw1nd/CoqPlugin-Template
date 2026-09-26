(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_successors_block_Lload
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d3e1b720dc5f.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_successors_block_Lload:
  forall chunk addr args dst bb,
    successors_block (Lload chunk addr args dst :: bb) = successors_block bb.
Proof.
  reflexivity.
Qed.

End CoqLoad_d3e1b720dc5f.
