(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: kill_builtin_res_BR
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_60b8b1b986ff.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma kill_builtin_res_BR :
  forall r ne,
    kill_builtin_res (BR r) ne = kill r ne.
Proof.
  reflexivity.
Qed.

End CoqLoad_60b8b1b986ff.
