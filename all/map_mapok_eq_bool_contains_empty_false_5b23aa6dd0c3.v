(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: contains_empty_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5b23aa6dd0c3.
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

Lemma lookup_empty_none : forall k,
    lookup k empty = None.
  Proof.
    intro k.
    destruct (lookup k empty) as [v0|] eqn:Hlk.
    - exfalso.
      apply (mapsto_empty k v0).
      apply lookup_some_mapsto.
      exact Hlk.
    - reflexivity.
  Qed.


(* Extracted target lemma. *)
Lemma contains_empty_false : forall k,
    contains k empty = false.
  Proof.
    intro k.
    unfold contains.
    rewrite lookup_empty_none.
    reflexivity.
  Qed.

End MapFacts.
End CoqLoad_5b23aa6dd0c3.
