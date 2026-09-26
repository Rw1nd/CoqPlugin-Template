(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_transfer_invalid_allocation_error
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_728207a6176f.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_transfer_invalid_allocation_error :
  forall f env shapes pc e shape,
    shapes ! pc = Some shape ->
    transfer_aux f env shape e = None ->
    exists m, transfer f env shapes pc (OK e) = Error m.
Proof.
  intros.
  unfold transfer.
  rewrite H.
  rewrite H0.
  eexists.
  reflexivity.
Qed.

End CoqLoad_728207a6176f.
