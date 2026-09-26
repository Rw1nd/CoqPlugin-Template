(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_add_equations_nil_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_076ebd7b018f.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_add_equations_nil_cons :
  forall m ml e,
    add_equations nil (m :: ml) e = None.
Proof.
  reflexivity.
Qed.

End CoqLoad_076ebd7b018f.
