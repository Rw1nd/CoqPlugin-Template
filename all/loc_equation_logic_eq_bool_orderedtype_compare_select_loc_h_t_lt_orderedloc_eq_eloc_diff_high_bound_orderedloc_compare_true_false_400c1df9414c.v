(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_select_loc_h_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_400c1df9414c.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_select_loc_h_spec :
  forall l q,
    select_loc_h l q =
    match OrderedLoc.compare (eloc q) (OrderedLoc.diff_high_bound l) with
    | GT _ => false
    | _ => true
    end.
Proof.
  reflexivity.
Qed.

End CoqLoad_400c1df9414c.
