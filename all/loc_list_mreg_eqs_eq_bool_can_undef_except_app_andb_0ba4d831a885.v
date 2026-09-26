(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_can_undef_except_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0ba4d831a885.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_can_undef_except_app :
  forall l ml1 ml2 e,
    can_undef_except l (ml1 ++ ml2) e =
    (can_undef_except l ml1 e && can_undef_except l ml2 e).
Proof.
  induction ml1 as [|m ml1 IH]; intros ml2 e.
  - reflexivity.
  - simpl.
    rewrite IH.
    destruct (Loc.eq l (R m) || loc_unconstrained (R m) e);
    destruct (can_undef_except l ml1 e);
    destruct (can_undef_except l ml2 e); reflexivity.
Qed.

End CoqLoad_0ba4d831a885.
