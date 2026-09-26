(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_EqSet_In_add_equation_2
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f41606fa39f8.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.

Lemma alloc_add_equation_eqs1 :
  forall q e,
    eqs1 (add_equation q e) = EqSet.add q (eqs1 e).
Proof.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma alloc_EqSet_In_add_equation_2 :
  forall e q1 q2,
    EqSet.In q1 (eqs1 e) ->
    EqSet.In q1 (eqs1 (add_equation q2 e)).
Proof.
  intros.
  rewrite alloc_add_equation_eqs1.
  apply EqSet.add_2.
  exact H.
Qed.

End CoqLoad_f41606fa39f8.
