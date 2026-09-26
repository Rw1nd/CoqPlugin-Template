(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: is_dead_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_37f0c4e32754.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma is_dead_false_iff :
  forall v,
    is_dead v = false <-> v <> Nothing.
Proof.
  destruct v; simpl; split; intros; try discriminate; try reflexivity; congruence.
Qed.

End CoqLoad_37f0c4e32754.
