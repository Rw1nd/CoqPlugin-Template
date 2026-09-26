(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: contains_add_remove_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ccd4f50cea25.
Require Import RelationClasses.

Require Import ExtLib.Structures.Maps.

Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.Reducible.

Section MapFacts.

Context {K V map : Type}.

Context {R : K -> K -> Prop}.

Context {M : Map K V map}.

Context {MO : MapOk R M}.

Lemma lookup_some_mapsto : forall k v (m : map),
    lookup k m = Some v ->
    mapsto k v m.
  Proof.
    intros k v m H.
    apply (proj1 (mapsto_lookup k v m)).
    exact H.
  Qed.

Lemma mapsto_lookup_some : forall k v (m : map),
    mapsto k v m ->
    lookup k m = Some v.
  Proof.
    intros k v m H.
    apply (proj2 (mapsto_lookup k v m)).
    exact H.
  Qed.

Lemma lookup_none_not_mapsto : forall k v (m : map),
    lookup k m = None ->
    ~ mapsto k v m.
  Proof.
    intros k v m Hlk Hm.
    apply mapsto_lookup_some in Hm.
    rewrite Hlk in Hm.
    discriminate Hm.
  Qed.

Lemma not_mapsto_lookup_none : forall k (m : map),
    (forall v, ~ mapsto k v m) ->
    lookup k m = None.
  Proof.
    intros k m H.
    destruct (lookup k m) as [v0|] eqn:Hlk.
    - exfalso.
      apply (H v0).
      apply lookup_some_mapsto.
      exact Hlk.
    - reflexivity.
  Qed.

Lemma lookup_add_neq : forall k v k' (m : map),
    ~ R k k' ->
    lookup k' (add k v m) = lookup k' m.
  Proof.
    intros k v k' m Hneq.
    destruct (lookup k' m) as [v0|] eqn:Hlk.
    - apply mapsto_lookup_some.
      apply (proj1 (@mapsto_add_neq K V map R M MO m k v k' Hneq v0)).
      apply lookup_some_mapsto.
      exact Hlk.
    - apply (not_mapsto_lookup_none k' (add k v m)).
      intros v0 Hm.
      apply (lookup_none_not_mapsto k' v0 m Hlk).
      apply (proj2 (@mapsto_add_neq K V map R M MO m k v k' Hneq v0)).
      exact Hm.
  Qed.

Lemma lookup_remove_neq : forall k k' (m : map),
    ~ R k k' ->
    lookup k' (remove k m) = lookup k' m.
  Proof.
    intros k k' m Hneq.
    destruct (lookup k' m) as [v0|] eqn:Hlk.
    - apply mapsto_lookup_some.
      apply (proj1 (@mapsto_remove_neq K V map R M MO m k k' Hneq v0)).
      apply lookup_some_mapsto.
      exact Hlk.
    - apply (not_mapsto_lookup_none k' (remove k m)).
      intros v0 Hm.
      apply (lookup_none_not_mapsto k' v0 m Hlk).
      apply (proj2 (@mapsto_remove_neq K V map R M MO m k k' Hneq v0)).
      exact Hm.
  Qed.

Lemma lookup_add_remove_neq : forall k v k' (m : map),
    ~ R k k' ->
    lookup k' (add k v (remove k m)) = lookup k' m.
  Proof.
    intros k v k' m Hneq.
    rewrite lookup_add_neq by exact Hneq.
    apply lookup_remove_neq.
    exact Hneq.
  Qed.


(* Extracted target lemma. *)
Lemma contains_add_remove_neq : forall k v k' (m : map),
    ~ R k k' ->
    contains k' (add k v (remove k m)) = contains k' m.
  Proof.
    intros k v k' m Hneq.
    unfold contains.
    rewrite lookup_add_remove_neq by exact Hneq.
    reflexivity.
  Qed.

End MapFacts.
End CoqLoad_ccd4f50cea25.
