(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_eqs_same_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b89629d9e0fb.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_eqs_same_iff :
  forall e q,
    EqSet2.In q (eqs2 e) <-> EqSet.In q (eqs1 e).
Proof.
  intros.
  exact (eqs_same e q).
Qed.

End CoqLoad_b89629d9e0fb.
