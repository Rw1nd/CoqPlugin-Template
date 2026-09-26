(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_LEq_lub_OK_Error
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a24630ad6201.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_LEq_lub_OK_Error :
  forall e m,
    LEq.lub (OK e) (Error m) = Error m.
Proof.
  reflexivity.
Qed.

End CoqLoad_a24630ad6201.
