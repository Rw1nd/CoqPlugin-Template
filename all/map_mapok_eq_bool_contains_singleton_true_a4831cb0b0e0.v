(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: singleton_contains_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a4831cb0b0e0.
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

Lemma lookup_add_eq : forall k v (m : map),
    lookup k (add k v m) = Some v.
  Proof.
    intros k v m.
    apply mapsto_lookup_some.
    apply mapsto_add_eq.
  Qed.

Lemma singleton_lookup_eq : forall k v,
    lookup k (singleton k v) = Some v.
  Proof.
    intros k v.
    unfold singleton.
    apply lookup_add_eq.
  Qed.


(* Extracted target lemma. *)
Lemma singleton_contains_eq : forall k v,
    contains k (singleton k v) = true.
  Proof.
    intros k v.
    unfold contains.
    rewrite singleton_lookup_eq.
    reflexivity.
  Qed.

End MapFacts.
End CoqLoad_a4831cb0b0e0.
