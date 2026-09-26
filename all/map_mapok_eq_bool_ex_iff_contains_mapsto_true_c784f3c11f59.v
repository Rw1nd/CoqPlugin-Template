(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: contains_true_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c784f3c11f59.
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

Lemma contains_true_iff_lookup_some : forall k (m : map),
    contains k m = true <-> exists v, lookup k m = Some v.
  Proof.
    intros k m.
    unfold contains.
    destruct (lookup k m) as [v0|] eqn:Hlk.
    - split.
      + intro H.
        exists v0.
        reflexivity.
      + intro H.
        reflexivity.
    - split.
      + intro Hc.
        discriminate Hc.
      + intros [v0 Hv0].
        discriminate Hv0.
  Qed.


(* Extracted target lemma. *)
Lemma contains_true_iff : forall k (m : map),
    contains k m = true <-> exists v, mapsto k v m.
  Proof.
    intros k m.
    split.
    - intro Hc.
      destruct (contains_true_iff_lookup_some k m) as [H1 H2].
      apply H1 in Hc.
      destruct Hc as [v Hv].
      exists v.
      apply lookup_some_mapsto.
      exact Hv.
    - intros [v Hm].
      destruct (contains_true_iff_lookup_some k m) as [H1 H2].
      apply H2.
      exists v.
      apply mapsto_lookup_some.
      exact Hm.
  Qed.

End MapFacts.
End CoqLoad_c784f3c11f59.
