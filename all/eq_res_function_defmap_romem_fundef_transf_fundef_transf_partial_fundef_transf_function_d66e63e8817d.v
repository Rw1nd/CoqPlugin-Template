(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_fundef_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d66e63e8817d.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_fundef_eq :
  forall dm rm fd,
    transf_fundef dm rm fd =
    AST.transf_partial_fundef (transf_function dm rm) fd.
Proof.
  reflexivity.
Qed.

End CoqLoad_d66e63e8817d.
