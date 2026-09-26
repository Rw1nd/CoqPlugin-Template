(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_norepet_pairwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_665c3e42eee1.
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

Lemma loc_notin_In :
  forall l ll x,
    Loc.notin l ll ->
    In x ll ->
    Loc.diff l x.
Proof.
  intros l ll; induction ll as [|a ll IH]; intros x Hnotin Hin.
  - contradiction.
  - simpl in Hnotin. destruct Hnotin as [Hd Hnotin].
    simpl in Hin. destruct Hin as [Hin | Hin].
    + subst x; exact Hd.
    + apply IH with (x := x); assumption.
Qed.


(* Extracted target lemma. *)
Lemma loc_norepet_pairwise :
  forall ll x y,
    Loc.norepet ll ->
    In x ll ->
    In y ll ->
    x <> y ->
    Loc.diff x y.
Proof.
  intros ll x y Hnr.
  induction Hnr as [|hd tl Hnot Hnr IH]; intros Hx Hy Hneq.
  - contradiction.
  - simpl in Hx, Hy.
    destruct Hx as [Hx | Hx]; destruct Hy as [Hy | Hy].
    + subst; contradiction.
    + subst x. eapply loc_notin_In; eauto.
    + subst y. apply loc_diff_sym. eapply loc_notin_In; eauto.
    + eapply IH; eauto.
Qed.

End CoqLoad_665c3e42eee1.
