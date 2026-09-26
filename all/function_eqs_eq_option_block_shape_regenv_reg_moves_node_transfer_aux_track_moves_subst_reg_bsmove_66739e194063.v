(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_transfer_aux_BSmove
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_66739e194063.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_transfer_aux_BSmove :
  forall f env src dst mv s e,
    transfer_aux f env (BSmove src dst mv s) e =
    track_moves env mv (subst_reg dst src e).
Proof.
  reflexivity.
Qed.

End CoqLoad_66739e194063.
