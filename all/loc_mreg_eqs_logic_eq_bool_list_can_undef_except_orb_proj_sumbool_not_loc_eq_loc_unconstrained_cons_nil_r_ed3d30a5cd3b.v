(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_can_undef_except_singleton
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ed3d30a5cd3b.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.

Lemma alloc_can_undef_except_nil :
  forall l e,
    can_undef_except l nil e = true.
Proof.
  reflexivity.
Qed.

Lemma alloc_can_undef_except_cons :
  forall l m ml e,
    can_undef_except l (m :: ml) e =
    ((Loc.eq l (R m) || loc_unconstrained (R m) e) &&
     can_undef_except l ml e).
Proof.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma alloc_can_undef_except_singleton :
  forall l m e,
    can_undef_except l (m :: nil) e =
    (Loc.eq l (R m) || loc_unconstrained (R m) e).
Proof.
  intros.
  rewrite alloc_can_undef_except_cons.
  rewrite alloc_can_undef_except_nil.
  destruct (Loc.eq l (R m) || loc_unconstrained (R m) e); reflexivity.
Qed.

End CoqLoad_ed3d30a5cd3b.
