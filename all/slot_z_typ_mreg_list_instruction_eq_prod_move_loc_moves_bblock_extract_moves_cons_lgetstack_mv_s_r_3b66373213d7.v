(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_extract_moves_Lgetstack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3b66373213d7.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_extract_moves_Lgetstack :
  forall accu sl ofs ty dst b,
    extract_moves accu (Lgetstack sl ofs ty dst :: b) =
    extract_moves (MV (S sl ofs ty) (R dst) :: accu) b.
Proof.
  reflexivity.
Qed.

End CoqLoad_3b66373213d7.
