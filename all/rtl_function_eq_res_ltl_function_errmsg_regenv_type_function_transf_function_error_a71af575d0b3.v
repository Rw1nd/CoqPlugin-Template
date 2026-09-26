(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_transf_function_type_error
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a71af575d0b3.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_transf_function_type_error :
  forall f m,
    type_function f = Error m ->
    transf_function f = Error m.
Proof.
  intros.
  unfold transf_function.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_a71af575d0b3.
