(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: is_int_zero_I
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d3ffa29e88e3.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma is_int_zero_I :
  forall n,
    is_int_zero (I n) = Int.eq n Int.zero.
Proof.
  reflexivity.
Qed.

End CoqLoad_d3ffa29e88e3.
