(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_disjoint_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_53349c746ddd.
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
Lemma loc_disjoint_sym :
  forall l1 l2,
    Loc.disjoint l1 l2 ->
    Loc.disjoint l2 l1.
Proof.
  unfold Loc.disjoint.
  intros l1 l2 H x2 x1 Hx2 Hx1.
  apply loc_diff_sym.
  apply H; assumption.
Qed.

End CoqLoad_53349c746ddd.
