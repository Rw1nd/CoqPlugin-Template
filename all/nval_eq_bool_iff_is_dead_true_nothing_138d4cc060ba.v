(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: is_dead_true_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_138d4cc060ba.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma is_dead_true_iff :
  forall v,
    is_dead v = true <-> v = Nothing.
Proof.
  destruct v; simpl; split; intros; try discriminate; try reflexivity; congruence.
Qed.

End CoqLoad_138d4cc060ba.
