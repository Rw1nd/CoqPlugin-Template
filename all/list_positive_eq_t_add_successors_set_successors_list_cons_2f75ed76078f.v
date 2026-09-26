(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: add_successors_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2f75ed76078f.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma add_successors_cons :
  forall pred from to rem,
    add_successors pred from (to :: rem) =
    add_successors (PTree.set to (from :: pred !!! to) pred) from rem.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_2f75ed76078f.
