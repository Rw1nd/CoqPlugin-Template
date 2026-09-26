(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_LEq_ge_OK_Error_absurd
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_efc884d17455.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_LEq_ge_OK_Error_absurd :
  forall e m,
    ~ LEq.ge (OK e) (Error m).
Proof.
  intros.
  simpl.
  tauto.
Qed.

End CoqLoad_efc884d17455.
