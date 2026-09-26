(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_EqSet2_In_add_equation_1
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fc2e08fe497a.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.

Lemma alloc_add_equation_eqs2 :
  forall q e,
    eqs2 (add_equation q e) = EqSet2.add q (eqs2 e).
Proof.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma alloc_EqSet2_In_add_equation_1 :
  forall e q,
    EqSet2.In q (eqs2 (add_equation q e)).
Proof.
  intros.
  rewrite alloc_add_equation_eqs2.
  apply EqSet2.add_1.
  reflexivity.
Qed.

End CoqLoad_fc2e08fe497a.
