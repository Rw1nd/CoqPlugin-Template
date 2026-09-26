(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_transf_function_regalloc_error
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3d7cdc662d14.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_transf_function_regalloc_error :
  forall f env m,
    type_function f = OK env ->
    regalloc f = Error m ->
    transf_function f = Error m.
Proof.
  intros.
  unfold transf_function.
  rewrite H.
  rewrite H0.
  reflexivity.
Qed.

End CoqLoad_3d7cdc662d14.
