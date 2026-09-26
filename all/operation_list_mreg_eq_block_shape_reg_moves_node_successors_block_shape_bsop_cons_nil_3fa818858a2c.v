(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_successors_block_shape_BSop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3fa818858a2c.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_successors_block_shape_BSop :
  forall op args res mv1 args' res' mv2 s,
    successors_block_shape (BSop op args res mv1 args' res' mv2 s) = s :: nil.
Proof.
  reflexivity.
Qed.

End CoqLoad_3fa818858a2c.
