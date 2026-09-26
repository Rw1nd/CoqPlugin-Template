(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_builtin_arg_BA_splitlong
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fdcc14f4e99e.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_builtin_arg_BA_splitlong :
  forall nv ne nm hi lo,
    transfer_builtin_arg nv (ne, nm) (BA_splitlong hi lo) =
    transfer_builtin_arg All (transfer_builtin_arg All (ne, nm) hi) lo.
Proof.
  reflexivity.
Qed.

End CoqLoad_fdcc14f4e99e.
