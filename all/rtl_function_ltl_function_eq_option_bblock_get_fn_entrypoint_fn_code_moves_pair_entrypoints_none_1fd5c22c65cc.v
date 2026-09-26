(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_pair_entrypoints_missing
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1fd5c22c65cc.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_pair_entrypoints_missing :
  forall f1 f2,
    (LTL.fn_code f2) ! (LTL.fn_entrypoint f2) = None ->
    pair_entrypoints f1 f2 = None.
Proof.
  intros.
  unfold pair_entrypoints.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_1fd5c22c65cc.
