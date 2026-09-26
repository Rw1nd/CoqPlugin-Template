(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_extract_moves_Lop_nonmove
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d9733c15856e.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_extract_moves_Lop_nonmove :
  forall accu op args res b,
    is_move_operation op args = None ->
    extract_moves accu (Lop op args res :: b) =
    (List.rev accu, Lop op args res :: b).
Proof.
  intros.
  simpl.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_d9733c15856e.
