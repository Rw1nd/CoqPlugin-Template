(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_analyze_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1afb0b19e87a.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_analyze_unfold :
  forall f env bsh,
    analyze f env bsh =
    DS.fixpoint_allnodes bsh successors_block_shape (transfer f env bsh).
Proof.
  reflexivity.
Qed.

End CoqLoad_1afb0b19e87a.
