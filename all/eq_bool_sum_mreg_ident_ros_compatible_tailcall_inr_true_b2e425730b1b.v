(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_ros_compatible_tailcall_inr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b2e425730b1b.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_ros_compatible_tailcall_inr :
  forall id,
    ros_compatible_tailcall (inr id) = true.
Proof.
  reflexivity.
Qed.

End CoqLoad_b2e425730b1b.
