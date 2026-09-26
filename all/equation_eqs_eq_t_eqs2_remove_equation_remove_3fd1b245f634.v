(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_remove_equation_eqs2
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3fd1b245f634.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_remove_equation_eqs2 :
  forall q e,
    eqs2 (remove_equation q e) = EqSet2.remove q (eqs2 e).
Proof.
  reflexivity.
Qed.

End CoqLoad_3fd1b245f634.
