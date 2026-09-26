(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_extract_moves_ext_Lop_Omakelong
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_031c72fcd90a.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_extract_moves_ext_Lop_Omakelong :
  forall accu arg1 arg2 res b,
    extract_moves_ext accu (Lop Omakelong (arg1 :: arg2 :: nil) res :: b) =
    extract_moves_ext (MVmakelong arg1 arg2 res :: accu) b.
Proof.
  reflexivity.
Qed.

End CoqLoad_031c72fcd90a.
