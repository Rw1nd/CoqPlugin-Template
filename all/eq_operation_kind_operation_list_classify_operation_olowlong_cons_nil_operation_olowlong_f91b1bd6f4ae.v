(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_classify_operation_Olowlong
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f91b1bd6f4ae.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_classify_operation_Olowlong :
  forall (A: Type) (arg: A),
    classify_operation Olowlong (arg :: nil) = operation_Olowlong arg.
Proof.
  reflexivity.
Qed.

End CoqLoad_f91b1bd6f4ae.
