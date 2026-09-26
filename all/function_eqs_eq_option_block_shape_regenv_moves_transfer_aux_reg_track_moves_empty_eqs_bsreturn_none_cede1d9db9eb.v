(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_transfer_aux_BSreturn_None
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cede1d9db9eb.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_transfer_aux_BSreturn_None :
  forall f env mv e,
    transfer_aux f env (BSreturn None mv) e =
    track_moves env mv empty_eqs.
Proof.
  reflexivity.
Qed.

End CoqLoad_cede1d9db9eb.
