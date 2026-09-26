(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_disjoint_no_overlap
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_27d2b50d2959.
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


(* Extracted target lemma. *)
Lemma loc_disjoint_no_overlap :
  forall l1 l2,
    Loc.disjoint l1 l2 ->
    Loc.no_overlap l1 l2.
Proof.
  unfold Loc.disjoint, Loc.no_overlap.
  intros l1 l2 H r Hr s Hs.
  right. apply H; assumption.
Qed.

End CoqLoad_27d2b50d2959.
