(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_extract_moves_ext_Lop_Ohighlong
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3dec69c49866.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_extract_moves_ext_Lop_Ohighlong :
  forall accu arg res b,
    extract_moves_ext accu (Lop Ohighlong (arg :: nil) res :: b) =
    extract_moves_ext (MVhighlong arg res :: accu) b.
Proof.
  reflexivity.
Qed.

End CoqLoad_3dec69c49866.
