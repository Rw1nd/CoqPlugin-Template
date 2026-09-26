(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_eqs_same_remove_equation
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d3fa38c890a6.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.

Lemma alloc_eqs_same_iff :
  forall e q,
    EqSet2.In q (eqs2 e) <-> EqSet.In q (eqs1 e).
Proof.
  intros.
  exact (eqs_same e q).
Qed.


(* Extracted target lemma. *)
Lemma alloc_eqs_same_remove_equation :
  forall e q q',
    EqSet2.In q' (eqs2 (remove_equation q e)) <->
    EqSet.In q' (eqs1 (remove_equation q e)).
Proof.
  intros.
  apply alloc_eqs_same_iff.
Qed.

End CoqLoad_d3fa38c890a6.
