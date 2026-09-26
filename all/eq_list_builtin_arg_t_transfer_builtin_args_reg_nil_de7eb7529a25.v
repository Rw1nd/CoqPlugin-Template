(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_builtin_args_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_de7eb7529a25.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_builtin_args_nil :
  forall na,
    transfer_builtin_args na nil = na.
Proof.
  reflexivity.
Qed.

End CoqLoad_de7eb7529a25.
