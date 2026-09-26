(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: analyze_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8de6780c8cf3.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma analyze_eq :
  forall f dm approx,
    analyze f dm approx =
    DS.fixpoint (fn_code f) successors_instr (transfer f dm approx).
Proof.
  reflexivity.
Qed.

End CoqLoad_8de6780c8cf3.
