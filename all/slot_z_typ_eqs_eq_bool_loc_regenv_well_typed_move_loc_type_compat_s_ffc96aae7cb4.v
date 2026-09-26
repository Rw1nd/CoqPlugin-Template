(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_well_typed_move_stack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ffc96aae7cb4.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_well_typed_move_stack :
  forall env sl ofs ty e,
    well_typed_move env (S sl ofs ty) e =
    loc_type_compat env (S sl ofs ty) e.
Proof.
  reflexivity.
Qed.

End CoqLoad_ffc96aae7cb4.
