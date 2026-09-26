(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_add_equation_ros_reg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4e420f95425d.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_add_equation_ros_reg :
  forall r mr e,
    add_equation_ros (inl r) (inl mr) e =
    Some (add_equation (Eq Full r (R mr)) e).
Proof.
  reflexivity.
Qed.

End CoqLoad_4e420f95425d.
