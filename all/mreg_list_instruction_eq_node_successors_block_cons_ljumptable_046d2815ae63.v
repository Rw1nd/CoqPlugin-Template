(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_successors_block_Ljumptable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_046d2815ae63.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_successors_block_Ljumptable:
  forall arg tbl bb,
    successors_block (Ljumptable arg tbl :: bb) = tbl.
Proof.
  reflexivity.
Qed.

End CoqLoad_046d2815ae63.
