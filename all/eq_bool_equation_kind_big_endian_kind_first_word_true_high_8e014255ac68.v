(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_kind_first_word_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8e014255ac68.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_kind_first_word_true :
  Archi.big_endian = true ->
  kind_first_word = High.
Proof.
  intro H.
  unfold kind_first_word.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_8e014255ac68.
