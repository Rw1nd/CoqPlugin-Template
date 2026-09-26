(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_destroyed_by_move_stack_src
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_47a9ae647b8b.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_destroyed_by_move_stack_src :
  forall sl ofs ty dst,
    destroyed_by_move (S sl ofs ty) dst = destroyed_by_getstack sl.
Proof.
  reflexivity.
Qed.

End CoqLoad_47a9ae647b8b.
