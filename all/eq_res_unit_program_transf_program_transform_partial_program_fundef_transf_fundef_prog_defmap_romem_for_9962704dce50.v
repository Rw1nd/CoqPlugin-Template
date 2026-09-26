(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_program_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9962704dce50.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_program_eq :
  forall p,
    transf_program p =
    transform_partial_program (transf_fundef (prog_defmap p) (romem_for p)) p.
Proof.
  reflexivity.
Qed.

End CoqLoad_9962704dce50.
