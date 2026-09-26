(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_instr_Ibuiltin_memcpy_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f04e6388c1d9.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_instr_Ibuiltin_memcpy_nil :
  forall dm approx an pc sz al res s,
    transf_instr dm approx an pc (Ibuiltin (EF_memcpy sz al) nil res s) =
    Ibuiltin (EF_memcpy sz al) nil res s.
Proof.
  reflexivity.
Qed.

End CoqLoad_f04e6388c1d9.
