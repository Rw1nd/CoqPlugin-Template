(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_well_typed_move_reg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9bddec21d9ff.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_well_typed_move_reg :
  forall env r e,
    well_typed_move env (R r) e = true.
Proof.
  reflexivity.
Qed.

End CoqLoad_9bddec21d9ff.
