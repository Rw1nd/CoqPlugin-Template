(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_builtin_args_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b4fc74e457c9.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_builtin_args_cons :
  forall na a al,
    transfer_builtin_args na (a :: al) =
    transfer_builtin_args (transfer_builtin_arg All na a) al.
Proof.
  reflexivity.
Qed.

End CoqLoad_b4fc74e457c9.
