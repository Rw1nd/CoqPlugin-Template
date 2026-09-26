(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_builtin_args_singleton
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_aef17766903c.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_builtin_args_singleton :
  forall na a,
    transfer_builtin_args na (a :: nil) = transfer_builtin_arg All na a.
Proof.
  reflexivity.
Qed.

End CoqLoad_aef17766903c.
