(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_empty_eqs_eqs2
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_26e21dfdb54f.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_empty_eqs_eqs2 :
  eqs2 empty_eqs = EqSet2.empty.
Proof.
  reflexivity.
Qed.

End CoqLoad_26e21dfdb54f.
