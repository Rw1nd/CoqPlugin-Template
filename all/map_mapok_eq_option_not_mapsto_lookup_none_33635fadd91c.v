(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: not_mapsto_lookup_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_33635fadd91c.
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

End MapFacts.
End CoqLoad_33635fadd91c.
