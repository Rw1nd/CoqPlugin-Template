(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_builtin_arg_BA_addrglobal
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9fbddfc78222.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_builtin_arg_BA_addrglobal :
  forall nv ne nm id ofs,
    transfer_builtin_arg nv (ne, nm) (BA_addrglobal id ofs) = (ne, nm).
Proof.
  reflexivity.
Qed.

End CoqLoad_9fbddfc78222.
