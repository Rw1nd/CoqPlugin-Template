(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_extract_moves_ext_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9828ba1977a8.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_extract_moves_ext_nil :
  forall accu,
    extract_moves_ext accu nil = (List.rev accu, nil).
Proof.
  reflexivity.
Qed.

End CoqLoad_9828ba1977a8.
