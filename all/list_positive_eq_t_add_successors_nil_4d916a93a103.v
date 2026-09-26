(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: add_successors_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4d916a93a103.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma add_successors_nil :
  forall pred from,
    add_successors pred from nil = pred.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_4d916a93a103.
