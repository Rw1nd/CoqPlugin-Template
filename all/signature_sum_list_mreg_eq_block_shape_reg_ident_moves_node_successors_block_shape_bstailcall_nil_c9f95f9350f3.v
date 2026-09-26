(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_successors_block_shape_BStailcall
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c9f95f9350f3.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_successors_block_shape_BStailcall :
  forall sg ros args mv1 ros',
    successors_block_shape (BStailcall sg ros args mv1 ros') = nil.
Proof.
  reflexivity.
Qed.

End CoqLoad_c9f95f9350f3.
