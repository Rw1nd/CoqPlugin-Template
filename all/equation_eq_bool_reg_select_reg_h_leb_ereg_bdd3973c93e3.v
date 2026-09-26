(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_select_reg_h_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bdd3973c93e3.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_select_reg_h_spec :
  forall r q,
    select_reg_h r q = Pos.leb (ereg q) r.
Proof.
  reflexivity.
Qed.

End CoqLoad_bdd3973c93e3.
