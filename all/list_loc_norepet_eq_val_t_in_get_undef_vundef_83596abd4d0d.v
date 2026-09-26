(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: locmap_get_undef_in_norepet
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_83596abd4d0d.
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

Lemma val_load_result_Vundef :
  forall chunk, Val.load_result chunk Vundef = Vundef.
Proof.
  intros chunk; destruct chunk; reflexivity.
Qed.

Lemma loc_diff_sym :
  forall l1 l2, Loc.diff l1 l2 -> Loc.diff l2 l1.
Proof.
  intros l1 l2 H.
  eapply Loc.diff_sym; eassumption.
Qed.

Lemma loc_diff_irrefl :
  forall l, ~ Loc.diff l l.
Proof.
  intros l.
  apply Loc.same_not_diff.
Qed.

Lemma locmap_get_set_same :
  forall l v m,
    Locmap.get l (Locmap.set l v m) =
    match l with
    | R _ => v
    | S _ _ ty => Val.load_result (chunk_of_type ty) v
    end.
Proof.
  intros l v m.
  unfold Locmap.get, Locmap.set.
  destruct (Loc.eq l l) as [E | NE].
  - destruct l; reflexivity.
  - exfalso; apply NE; reflexivity.
Qed.

Lemma locmap_get_set_vundef_same :
  forall l m,
    Locmap.get l (Locmap.set l Vundef m) = Vundef.
Proof.
  intros l m.
  rewrite locmap_get_set_same.
  destruct l; simpl.
  - reflexivity.
  - apply val_load_result_Vundef.
Qed.

Lemma locmap_get_set_diff :
  forall l1 l2 v m,
    Loc.diff l1 l2 ->
    Locmap.get l2 (Locmap.set l1 v m) = Locmap.get l2 m.
Proof.
  intros l1 l2 v m Hdiff.
  unfold Locmap.get, Locmap.set.
  destruct (Loc.eq l1 l2) as [E | NE].
  - subst l2. exfalso. apply (loc_diff_irrefl l1). exact Hdiff.
  - destruct (Loc.diff_dec l1 l2) as [D | ND].
    + reflexivity.
    + contradiction.
Qed.

Lemma locmap_get_undef_notin :
  forall ll m l,
    Loc.notin l ll ->
    Locmap.get l (Locmap.undef ll m) = Locmap.get l m.
Proof.
  intros ll; induction ll as [|a ll IH]; intros m l Hnotin; simpl in *.
  - reflexivity.
  - destruct Hnotin as [Hd Hnotin].
    rewrite IH by exact Hnotin.
    apply locmap_get_set_diff.
    apply loc_diff_sym.
    exact Hd.
Qed.

Lemma locmap_get_undef_head :
  forall l ll m,
    Loc.notin l ll ->
    Locmap.get l (Locmap.undef (l :: ll) m) = Vundef.
Proof.
  intros l ll m Hnotin.
  simpl.
  rewrite (locmap_get_undef_notin ll (Locmap.set l Vundef m) l Hnotin).
  apply locmap_get_set_vundef_same.
Qed.


(* Extracted target lemma. *)
Lemma locmap_get_undef_in_norepet :
  forall ll,
    Loc.norepet ll ->
    forall l m,
      In l ll ->
      Locmap.get l (Locmap.undef ll m) = Vundef.
Proof.
  intros ll Hnr.
  induction Hnr as [|hd tl Hnot Hnr IH]; intros l m Hin.
  - contradiction.
  - simpl in Hin.
    destruct Hin as [Hin | Hin].
    + subst l.
      apply locmap_get_undef_head.
      exact Hnot.
    + simpl.
      apply IH.
      exact Hin.
Qed.

End CoqLoad_83596abd4d0d.
