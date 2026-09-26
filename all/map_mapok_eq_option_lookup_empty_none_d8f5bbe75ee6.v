(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: lookup_empty_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d8f5bbe75ee6.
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


(* Extracted target lemma. *)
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

End MapFacts.
End CoqLoad_d8f5bbe75ee6.
