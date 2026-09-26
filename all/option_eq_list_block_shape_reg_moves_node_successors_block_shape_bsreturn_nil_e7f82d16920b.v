(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_successors_block_shape_BSreturn
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e7f82d16920b.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_successors_block_shape_BSreturn :
  forall arg mv,
    successors_block_shape (BSreturn arg mv) = nil.
Proof.
  reflexivity.
Qed.

End CoqLoad_e7f82d16920b.
