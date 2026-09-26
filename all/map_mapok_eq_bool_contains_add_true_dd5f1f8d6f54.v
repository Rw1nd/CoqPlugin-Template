(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: contains_add_shadow
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dd5f1f8d6f54.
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

Lemma lookup_add_shadow : forall k v v' (m : map),
    lookup k (add k v (add k v' m)) = Some v.
  Proof.
    intros k v v' m.
    apply lookup_add_eq.
  Qed.


(* Extracted target lemma. *)
Lemma contains_add_shadow : forall k v v' (m : map),
    contains k (add k v (add k v' m)) = true.
  Proof.
    intros k v v' m.
    unfold contains.
    rewrite lookup_add_shadow.
    reflexivity.
  Qed.

End MapFacts.
End CoqLoad_dd5f1f8d6f54.
