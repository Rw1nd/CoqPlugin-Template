(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_check_succ_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6bc46612c56b.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_check_succ_nil :
  forall s,
    check_succ s nil = false.
Proof.
  reflexivity.
Qed.

End CoqLoad_6bc46612c56b.
