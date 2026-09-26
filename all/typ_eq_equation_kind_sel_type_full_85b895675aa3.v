(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_sel_type_Full
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_85b895675aa3.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_sel_type_Full :
  forall ty,
    sel_type Full ty = ty.
Proof.
  reflexivity.
Qed.

End CoqLoad_85b895675aa3.
