(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_builtin_arg_BA_float
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_975bb5d94042.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_builtin_arg_BA_float :
  forall nv ne nm c,
    transfer_builtin_arg nv (ne, nm) (BA_float c) = (ne, nm).
Proof.
  reflexivity.
Qed.

End CoqLoad_975bb5d94042.
