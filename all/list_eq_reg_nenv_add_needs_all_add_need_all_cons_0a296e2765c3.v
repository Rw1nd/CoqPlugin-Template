(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: add_needs_all_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0a296e2765c3.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma add_needs_all_cons :
  forall r rs ne,
    add_needs_all (r :: rs) ne = add_need_all r (add_needs_all rs ne).
Proof.
  reflexivity.
Qed.

End CoqLoad_0a296e2765c3.
