(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_EqSet2_not_In_empty_eqs
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8b1b1140a241.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.

Lemma alloc_empty_eqs_eqs2 :
  eqs2 empty_eqs = EqSet2.empty.
Proof.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma alloc_EqSet2_not_In_empty_eqs :
  forall q,
    ~ EqSet2.In q (eqs2 empty_eqs).
Proof.
  intro q.
  rewrite alloc_empty_eqs_eqs2.
  apply EqSet2.empty_1.
Qed.

End CoqLoad_8b1b1140a241.
