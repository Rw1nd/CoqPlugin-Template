(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_transf_fundef_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_884f85db0ea5.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_transf_fundef_unfold :
  forall fd,
    transf_fundef fd = AST.transf_partial_fundef transf_function fd.
Proof.
  reflexivity.
Qed.

End CoqLoad_884f85db0ea5.
