(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_no_overlap_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_09ecea33154a.
From Coq Require Import OrderedType.

From compcert Require Import Coqlib Maps Ordered AST Values.

From compcert Require Export Machregs.

From compcert Require Import Locations.

Require Import List ZArith Lia.

Definition getpair := Locmap.getpair.

Definition setpair := Locmap.setpair.

Definition setres := Locmap.setres.

Import ListNotations.

Open Scope Z_scope.

Lemma loc_diff_sym :
  forall l1 l2, Loc.diff l1 l2 -> Loc.diff l2 l1.
Proof.
  intros l1 l2 H.
  eapply Loc.diff_sym; eassumption.
Qed.


(* Extracted target lemma. *)
Lemma loc_no_overlap_sym :
  forall l1 l2,
    Loc.no_overlap l1 l2 ->
    Loc.no_overlap l2 l1.
Proof.
  unfold Loc.no_overlap.
  intros l1 l2 H r Hr s Hs.
  specialize (H s Hs r Hr).
  destruct H as [Heq | Hd].
  - left; symmetry; exact Heq.
  - right; apply loc_diff_sym; exact Hd.
Qed.

End CoqLoad_09ecea33154a.
