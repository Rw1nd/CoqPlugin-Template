(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_EqSet_not_In_remove_equation_1
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a271cb5b098d.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.

Lemma alloc_remove_equation_eqs1 :
  forall q e,
    eqs1 (remove_equation q e) = EqSet.remove q (eqs1 e).
Proof.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma alloc_EqSet_not_In_remove_equation_1 :
  forall e q,
    ~ EqSet.In q (eqs1 (remove_equation q e)).
Proof.
  intros.
  rewrite alloc_remove_equation_eqs1.
  apply EqSet.remove_1.
  reflexivity.
Qed.

End CoqLoad_a271cb5b098d.
