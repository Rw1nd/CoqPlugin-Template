(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: locmap_get_set_commut
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b8022a58656f.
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
Lemma locmap_get_set_commut :
  forall l1 v1 l2 v2 m p,
    Loc.diff l1 l2 ->
    Locmap.get p (Locmap.set l1 v1 (Locmap.set l2 v2 m)) =
    Locmap.get p (Locmap.set l2 v2 (Locmap.set l1 v1 m)).
Proof.
  intros l1 v1 l2 v2 m p Hdiff.
  destruct (Loc.eq p l1) as [E1 | N1].
  - subst p.
    rewrite locmap_get_set_same.
    rewrite locmap_get_set_diff.
    + rewrite locmap_get_set_same. reflexivity.
    + apply loc_diff_sym. exact Hdiff.
  - destruct (Loc.eq p l2) as [E2 | N2].
    + subst p.
      rewrite locmap_get_set_diff.
      * repeat rewrite locmap_get_set_same. reflexivity.
      * exact Hdiff.
    + destruct (Loc.diff_dec l1 p) as [Hd1 | Hnd1].
      * destruct (Loc.diff_dec l2 p) as [Hd2 | Hnd2].
        -- rewrite locmap_get_set_diff by exact Hd1.
           rewrite locmap_get_set_diff by exact Hd2.
           rewrite locmap_get_set_diff by exact Hd2.
           rewrite locmap_get_set_diff by exact Hd1.
           reflexivity.
        -- rewrite locmap_get_set_diff by exact Hd1.
           rewrite locmap_get_set_overlap with (l1 := l2) (l2 := p)
             (v := v2) (m := m); try assumption; try congruence.
           rewrite locmap_get_set_overlap with (l1 := l2) (l2 := p)
             (v := v2) (m := Locmap.set l1 v1 m); try assumption; try congruence.
           
      * destruct (Loc.diff_dec l2 p) as [Hd2 | Hnd2].
        -- rewrite locmap_get_set_overlap with (l1 := l1) (l2 := p)
             (v := v1) (m := Locmap.set l2 v2 m); try assumption; try congruence.
           rewrite locmap_get_set_diff by exact Hd2.
           rewrite locmap_get_set_overlap with (l1 := l1) (l2 := p)
             (v := v1) (m := m); try assumption; try congruence.
          
        -- rewrite locmap_get_set_overlap with (l1 := l1) (l2 := p)
             (v := v1) (m := Locmap.set l2 v2 m); try assumption; try congruence.
           rewrite locmap_get_set_overlap with (l1 := l2) (l2 := p)
             (v := v2) (m := Locmap.set l1 v1 m); try assumption; try congruence.
           
Qed.

End CoqLoad_b8022a58656f.
