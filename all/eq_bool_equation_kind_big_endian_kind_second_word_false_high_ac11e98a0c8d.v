(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_kind_second_word_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ac11e98a0c8d.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_kind_second_word_false :
  Archi.big_endian = false ->
  kind_second_word = High.
Proof.
  intro H.
  unfold kind_second_word.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_ac11e98a0c8d.
