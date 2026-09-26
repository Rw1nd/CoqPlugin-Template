(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_can_undef_except_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d39cc09c39ba.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_can_undef_except_nil :
  forall l e,
    can_undef_except l nil e = true.
Proof.
  reflexivity.
Qed.

End CoqLoad_d39cc09c39ba.
