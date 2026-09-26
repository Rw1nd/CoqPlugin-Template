(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_destroyed_by_move_stack_dst
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d483e378fd51.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_destroyed_by_move_stack_dst :
  forall r sl ofs ty,
    destroyed_by_move (R r) (S sl ofs ty) = destroyed_by_setstack ty.
Proof.
  reflexivity.
Qed.

End CoqLoad_d483e378fd51.
