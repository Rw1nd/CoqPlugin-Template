(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: add_opt_need_all_None
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2226ba348ea8.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma add_opt_need_all_None :
  forall ne,
    add_opt_need_all None ne = ne.
Proof.
  reflexivity.
Qed.

End CoqLoad_2226ba348ea8.
