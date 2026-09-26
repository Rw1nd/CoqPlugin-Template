(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_instr_Icond_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_87543d83019e.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_instr_Icond_eq :
  forall dm approx an pc cond args s1 s2,
    transf_instr dm approx an pc (Icond cond args s1 s2) =
    if peq s1 s2 then Inop s1 else Icond cond args s1 s2.
Proof.
  reflexivity.
Qed.

End CoqLoad_87543d83019e.
