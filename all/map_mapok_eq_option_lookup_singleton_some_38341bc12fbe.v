(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: lookup_singleton_eq_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_38341bc12fbe.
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
Lemma lookup_singleton_eq_inv : forall k v v',
    lookup k (singleton k v) = Some v' ->
    v' = v.
  Proof.
    intros k v v' Hlk.
    rewrite singleton_lookup_eq in Hlk.
    inversion Hlk.
    reflexivity.
  Qed.

End MapFacts.
End CoqLoad_38341bc12fbe.
