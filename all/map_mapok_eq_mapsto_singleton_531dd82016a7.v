(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: mapsto_singleton_eq_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_531dd82016a7.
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
Lemma mapsto_singleton_eq_inv : forall k v v',
    mapsto k v' (singleton k v) ->
    v' = v.
  Proof.
    intros k v v' Hm.
    apply mapsto_lookup_some in Hm.
    rewrite singleton_lookup_eq in Hm.
    inversion Hm.
    reflexivity.
  Qed.

End MapFacts.
End CoqLoad_531dd82016a7.
