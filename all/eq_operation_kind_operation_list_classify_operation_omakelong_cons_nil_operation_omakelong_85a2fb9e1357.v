(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_classify_operation_Omakelong
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_85a2fb9e1357.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_classify_operation_Omakelong :
  forall (A: Type) (arg1 arg2: A),
    classify_operation Omakelong (arg1 :: arg2 :: nil) =
    operation_Omakelong arg1 arg2.
Proof.
  reflexivity.
Qed.

End CoqLoad_85a2fb9e1357.
