(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_alloc_global_get_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_988d97c0dd68.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_alloc_global_get_other :
  forall rm idg id',
    fst idg <> id' ->
    (alloc_global rm idg) ! id' = rm ! id'.
Proof.
  intros rm [id gd] id' Hneq.
  assert (Hneq' : id' <> id).
  { intro Heq. apply Hneq. symmetry. exact Heq. }
  destruct gd as [f | v]; simpl.
  - apply PTree.gro. exact Hneq'.
  - destruct ((gvar_readonly v && negb (gvar_volatile v) &&
               definitive_initializer (gvar_init v))) eqn:Hcond.
    + apply PTree.gso. exact Hneq'.
    + apply PTree.gro. exact Hneq'.
Qed.

End CoqLoad_988d97c0dd68.
