(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_builtin_args_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_90b52b31faf4.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_builtin_args_eq :
  forall na al,
    transfer_builtin_args na al = List.fold_left (transfer_builtin_arg All) al na.
Proof.
  reflexivity.
Qed.

End CoqLoad_90b52b31faf4.
