(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_builtin_arg_BA_loadglobal
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0e73fc759157.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_builtin_arg_BA_loadglobal :
  forall nv ne nm chunk id ofs,
    transfer_builtin_arg nv (ne, nm) (BA_loadglobal chunk id ofs) =
    (ne, nmem_add nm (Gl id ofs) (size_chunk chunk)).
Proof.
  reflexivity.
Qed.

End CoqLoad_0e73fc759157.
