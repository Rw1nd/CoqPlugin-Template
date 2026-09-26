(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_transfer_ok_shape
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9fdd03fb2bdd.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_transfer_ok_shape :
  forall f env shapes pc e shape e',
    shapes ! pc = Some shape ->
    transfer_aux f env shape e = Some e' ->
    transfer f env shapes pc (OK e) = OK e'.
Proof.
  intros.
  unfold transfer.
  rewrite H.
  rewrite H0.
  reflexivity.
Qed.

End CoqLoad_9fdd03fb2bdd.
