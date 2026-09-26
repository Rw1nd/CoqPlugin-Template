(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_reg_loc_unconstrained_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_94fbd8d9f2ca.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_reg_loc_unconstrained_unfold :
  forall r l e,
    reg_loc_unconstrained r l e =
    (reg_unconstrained r e && loc_unconstrained l e).
Proof.
  reflexivity.
Qed.

End CoqLoad_94fbd8d9f2ca.
