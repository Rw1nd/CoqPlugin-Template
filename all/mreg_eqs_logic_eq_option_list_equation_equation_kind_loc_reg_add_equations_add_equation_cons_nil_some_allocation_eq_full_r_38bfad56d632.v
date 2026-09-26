(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_add_equations_singleton
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_38bfad56d632.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_add_equations_singleton :
  forall r m e,
    add_equations (r :: nil) (m :: nil) e =
    Some (add_equation (Eq Full r (R m)) e).
Proof.
  reflexivity.
Qed.

End CoqLoad_38bfad56d632.
