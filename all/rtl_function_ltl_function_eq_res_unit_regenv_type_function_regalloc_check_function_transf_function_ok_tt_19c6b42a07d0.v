(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_transf_function_success
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_19c6b42a07d0.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_transf_function_success :
  forall f env tf,
    type_function f = OK env ->
    regalloc f = OK tf ->
    check_function f tf env = OK tt ->
    transf_function f = OK tf.
Proof.
  intros.
  unfold transf_function.
  rewrite H.
  rewrite H0.
  simpl.
  rewrite H1.
  reflexivity.
Qed.

End CoqLoad_19c6b42a07d0.
