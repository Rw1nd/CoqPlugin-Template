(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_instr_Itailcall
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6cf078da2d54.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_instr_Itailcall :
  forall dm approx an pc sig ros args,
    transf_instr dm approx an pc (Itailcall sig ros args) =
    Itailcall sig ros args.
Proof.
  reflexivity.
Qed.

End CoqLoad_6cf078da2d54.
