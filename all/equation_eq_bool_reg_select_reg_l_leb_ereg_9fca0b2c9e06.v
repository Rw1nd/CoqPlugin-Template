(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_select_reg_l_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9fca0b2c9e06.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_select_reg_l_spec :
  forall r q,
    select_reg_l r q = Pos.leb r (ereg q).
Proof.
  reflexivity.
Qed.

End CoqLoad_9fca0b2c9e06.
