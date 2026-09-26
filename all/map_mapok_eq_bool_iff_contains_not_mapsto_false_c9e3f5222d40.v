(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: contains_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c9e3f5222d40.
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

Lemma contains_false_iff_lookup_none : forall k (m : map),
    contains k m = false <-> lookup k m = None.
  Proof.
    intros k m.
    unfold contains.
    destruct (lookup k m) as [v0|] eqn:Hlk.
    - split.
      + intro Hc.
        discriminate Hc.
      + intro Hn.
        discriminate Hn.
    - split.
      + intro H.
        reflexivity.
      + intro H.
        reflexivity.
  Qed.


(* Extracted target lemma. *)
Lemma contains_false_iff : forall k (m : map),
    contains k m = false <-> forall v, ~ mapsto k v m.
  Proof.
    intros k m.
    split.
    - intros Hc v Hm.
      apply mapsto_lookup_some in Hm.
      apply contains_false_iff_lookup_none in Hc.
      rewrite Hc in Hm.
      discriminate Hm.
    - intro H.
      apply contains_false_iff_lookup_none.
      apply not_mapsto_lookup_none.
      exact H.
  Qed.

End MapFacts.
End CoqLoad_c9e3f5222d40.
