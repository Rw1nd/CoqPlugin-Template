(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: successors_list_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0337b845480f.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma successors_list_eq :
  forall successors pc,
    successors_list successors pc =
    match successors ! pc with
    | None => nil
    | Some l => l
    end.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_0337b845480f.
