(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_romem_consistent_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_55bda08f4bc4.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_romem_consistent_empty :
  romem_consistent (PTree.empty (globdef fundef unit)) (PTree.empty ablock).
Proof.
  unfold romem_consistent.
  intros id ab H.
  rewrite PTree.gempty in H.
  discriminate.
Qed.

End CoqLoad_55bda08f4bc4.
