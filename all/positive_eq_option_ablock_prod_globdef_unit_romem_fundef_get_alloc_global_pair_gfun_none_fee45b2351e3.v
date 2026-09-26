(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_alloc_global_get_same_fun
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fee45b2351e3.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_alloc_global_get_same_fun :
  forall rm id f,
    (alloc_global rm (id, Gfun f)) ! id = None.
Proof.
  intros. unfold alloc_global. simpl. apply PTree.grs.
Qed.

End CoqLoad_fee45b2351e3.
