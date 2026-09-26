(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_instr_Inop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3584845d4947.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_instr_Inop :
  forall dm approx an pc s,
    transf_instr dm approx an pc (Inop s) = Inop s.
Proof.
  reflexivity.
Qed.

End CoqLoad_3584845d4947.
