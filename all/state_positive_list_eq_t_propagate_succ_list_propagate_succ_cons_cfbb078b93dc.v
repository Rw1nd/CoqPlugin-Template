(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: propagate_succ_list_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cfbb078b93dc.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma propagate_succ_list_cons :
  forall s out n rem,
    propagate_succ_list s out (n :: rem) =
    propagate_succ_list (propagate_succ s out n) out rem.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_cfbb078b93dc.
