(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_builtin_arg_BA_loadstack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_de51748ae1f9.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_builtin_arg_BA_loadstack :
  forall nv ne nm chunk ofs,
    transfer_builtin_arg nv (ne, nm) (BA_loadstack chunk ofs) =
    (ne, nmem_add nm (Stk ofs) (size_chunk chunk)).
Proof.
  reflexivity.
Qed.

End CoqLoad_de51748ae1f9.
