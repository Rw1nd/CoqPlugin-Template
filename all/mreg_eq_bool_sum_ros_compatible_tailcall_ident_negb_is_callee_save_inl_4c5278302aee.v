(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_ros_compatible_tailcall_inl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4c5278302aee.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_ros_compatible_tailcall_inl :
  forall r,
    ros_compatible_tailcall (inl r) = negb (is_callee_save r).
Proof.
  reflexivity.
Qed.

End CoqLoad_4c5278302aee.
