(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: add_needs_cons_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5d473ff59783.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma add_needs_cons_nil :
  forall r rs ne,
    add_needs (r :: rs) nil ne = add_needs_all (r :: rs) ne.
Proof.
  reflexivity.
Qed.

End CoqLoad_5d473ff59783.
