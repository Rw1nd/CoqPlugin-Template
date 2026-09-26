(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_destroyed_by_move_regs
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9158b5461c0a.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_destroyed_by_move_regs :
  forall r1 r2,
    destroyed_by_move (R r1) (R r2) = destroyed_by_op Omove.
Proof.
  reflexivity.
Qed.

End CoqLoad_9158b5461c0a.
