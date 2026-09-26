(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_can_undef_singleton
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1e88772c53e6.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.

Lemma alloc_can_undef_nil :
  forall e,
    can_undef nil e = true.
Proof.
  reflexivity.
Qed.

Lemma alloc_can_undef_cons :
  forall m ml e,
    can_undef (m :: ml) e =
    (loc_unconstrained (R m) e && can_undef ml e).
Proof.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma alloc_can_undef_singleton :
  forall m e,
    can_undef (m :: nil) e = loc_unconstrained (R m) e.
Proof.
  intros.
  rewrite alloc_can_undef_cons.
  rewrite alloc_can_undef_nil.
  destruct (loc_unconstrained (R m) e); reflexivity.
Qed.

End CoqLoad_1e88772c53e6.
