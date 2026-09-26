(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: add_opt_need_all_Some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7443119f9f42.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma add_opt_need_all_Some :
  forall r ne,
    add_opt_need_all (Some r) ne = add_need_all r ne.
Proof.
  reflexivity.
Qed.

End CoqLoad_7443119f9f42.
