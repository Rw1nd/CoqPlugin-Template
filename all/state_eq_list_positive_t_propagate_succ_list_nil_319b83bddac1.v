(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: propagate_succ_list_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_319b83bddac1.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma propagate_succ_list_nil :
  forall s out,
    propagate_succ_list s out nil = s.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_319b83bddac1.
