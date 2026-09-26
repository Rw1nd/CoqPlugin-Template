(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: locmap_get_set_shadow
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_06fedf621e4e.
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

Lemma locmap_get_set_overlap :
  forall l1 l2 v m,
    l1 <> l2 ->
    ~ Loc.diff l1 l2 ->
    Locmap.get l2 (Locmap.set l1 v m) = Vundef.
Proof.
  intros l1 l2 v m Hneq Hndiff.
  unfold Locmap.get, Locmap.set.
  destruct (Loc.eq l1 l2) as [E | NE].
  - contradiction.
  - destruct (Loc.diff_dec l1 l2) as [D | ND].
    + contradiction.
    + reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma locmap_get_set_shadow :
  forall l v1 v2 m p,
    Locmap.get p (Locmap.set l v2 (Locmap.set l v1 m)) =
    Locmap.get p (Locmap.set l v2 m).
Proof.
  intros l v1 v2 m p.
  destruct (Loc.eq l p) as [E | NE].
  - subst p.
    repeat rewrite locmap_get_set_same.
    reflexivity.
  - destruct (Loc.diff_dec l p) as [Hd | Hnd].
    + rewrite
        (locmap_get_set_diff l p v2 (Locmap.set l v1 m) Hd).
      rewrite
        (locmap_get_set_diff l p v1 m Hd).
      rewrite
        (locmap_get_set_diff l p v2 m Hd).
      reflexivity.
    + rewrite locmap_get_set_overlap with (l1 := l) (l2 := p)
        (v := v2) (m := Locmap.set l v1 m); try assumption.
      rewrite locmap_get_set_overlap with (l1 := l) (l2 := p)
        (v := v2) (m := m); try assumption.
      reflexivity.
Qed.

End CoqLoad_06fedf621e4e.
