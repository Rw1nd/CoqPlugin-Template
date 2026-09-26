(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: is_dead_Nothing
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_34e1eaedb31a.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma is_dead_Nothing :
  is_dead Nothing = true.
Proof.
  reflexivity.
Qed.

End CoqLoad_34e1eaedb31a.
