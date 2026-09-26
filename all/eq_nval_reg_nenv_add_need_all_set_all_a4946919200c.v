(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: add_need_all_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a4946919200c.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma add_need_all_eq :
  forall r ne,
    add_need_all r ne = NE.set r All ne.
Proof.
  reflexivity.
Qed.

End CoqLoad_a4946919200c.
