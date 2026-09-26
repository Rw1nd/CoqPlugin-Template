(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: add_needs_nil_regs
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d19cedc51933.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma add_needs_nil_regs :
  forall nvl ne,
    add_needs nil nvl ne = ne.
Proof.
  reflexivity.
Qed.

End CoqLoad_d19cedc51933.
