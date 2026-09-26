(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: lookup_none_not_mapsto
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_92c10c824ca2.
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
Lemma lookup_none_not_mapsto : forall k v (m : map),
    lookup k m = None ->
    ~ mapsto k v m.
  Proof.
    intros k v m Hlk Hm.
    apply mapsto_lookup_some in Hm.
    rewrite Hlk in Hm.
    discriminate Hm.
  Qed.

End MapFacts.
End CoqLoad_92c10c824ca2.
