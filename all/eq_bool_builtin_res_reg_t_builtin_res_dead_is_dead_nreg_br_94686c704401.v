(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: builtin_res_dead_BR
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_94686c704401.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma builtin_res_dead_BR :
  forall r ne,
    builtin_res_dead (BR r) ne = is_dead (nreg ne r).
Proof.
  reflexivity.
Qed.

End CoqLoad_94686c704401.
