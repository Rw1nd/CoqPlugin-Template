(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: mapsto_functional
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d33db243fb72.
Require Import RelationClasses.

Require Import ExtLib.Structures.Maps.

Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.Reducible.

Section MapFacts.

Context {K V map : Type}.

Context {R : K -> K -> Prop}.

Context {M : Map K V map}.

Context {MO : MapOk R M}.

Lemma mapsto_lookup_some : forall k v (m : map),
    mapsto k v m ->
    lookup k m = Some v.
  Proof.
    intros k v m H.
    apply (proj2 (mapsto_lookup k v m)).
    exact H.
  Qed.


(* Extracted target lemma. *)
Lemma mapsto_functional : forall k v v' (m : map),
    mapsto k v m ->
    mapsto k v' m ->
    v = v'.
  Proof.
    intros k v v' m H1 H2.
    apply mapsto_lookup_some in H1.
    apply mapsto_lookup_some in H2.
    rewrite H1 in H2.
    inversion H2.
    reflexivity.
  Qed.

End MapFacts.
End CoqLoad_d33db243fb72.
