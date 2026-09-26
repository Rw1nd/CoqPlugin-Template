(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_extract_moves_Lsetstack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cdfae3d738bd.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_extract_moves_Lsetstack :
  forall accu src sl ofs ty b,
    extract_moves accu (Lsetstack src sl ofs ty :: b) =
    extract_moves (MV (R src) (S sl ofs ty) :: accu) b.
Proof.
  reflexivity.
Qed.

End CoqLoad_cdfae3d738bd.
