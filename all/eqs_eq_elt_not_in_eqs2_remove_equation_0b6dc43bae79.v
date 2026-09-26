(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_EqSet2_In_remove_equation_2
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0b6dc43bae79.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.

Lemma alloc_remove_equation_eqs2 :
  forall q e,
    eqs2 (remove_equation q e) = EqSet2.remove q (eqs2 e).
Proof.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma alloc_EqSet2_In_remove_equation_2 :
  forall e q1 q2,
    q1 <> q2 ->
    EqSet2.In q1 (eqs2 e) ->
    EqSet2.In q1 (eqs2 (remove_equation q2 e)).
Proof.
  intros.
  rewrite alloc_remove_equation_eqs2.
  apply EqSet2.remove_2.
  - intro Heq. apply H. symmetry. exact Heq.
  - exact H0.
Qed.

End CoqLoad_0b6dc43bae79.
