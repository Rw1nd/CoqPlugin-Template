(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: contains_remove_shadow
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ffaae570389a.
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

Lemma lookup_remove_eq : forall k (m : map),
    lookup k (remove k m) = None.
  Proof.
    intros k m.
    destruct (lookup k (remove k m)) as [v0|] eqn:Hlk.
    - exfalso.
      apply (mapsto_remove_eq m k v0).
      apply lookup_some_mapsto.
      exact Hlk.
    - reflexivity.
  Qed.

Lemma lookup_remove_shadow : forall k (m : map),
    lookup k (remove k (remove k m)) = None.
  Proof.
    intros k m.
    apply lookup_remove_eq.
  Qed.


(* Extracted target lemma. *)
Lemma contains_remove_shadow : forall k (m : map),
    contains k (remove k (remove k m)) = false.
  Proof.
    intros k m.
    unfold contains.
    rewrite lookup_remove_shadow.
    reflexivity.
  Qed.

End MapFacts.
End CoqLoad_ffaae570389a.
