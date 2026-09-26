(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: mapsto_remove_neq_backward
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9c1d66053c5a.
Require Import RelationClasses.

Require Import ExtLib.Structures.Maps.

Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.Reducible.

Section MapFacts.

Context {K V map : Type}.

Context {R : K -> K -> Prop}.

Context {M : Map K V map}.

Context {MO : MapOk R M}.


(* Extracted target lemma. *)
Lemma mapsto_remove_neq_backward : forall k k' v' (m : map),
    ~ R k k' ->
    mapsto k' v' (remove k m) ->
    mapsto k' v' m.
  Proof.
    intros k k' v' m Hneq Hm.
    apply (proj2 (@mapsto_remove_neq K V map R M MO m k k' Hneq v')).
    exact Hm.
  Qed.

End MapFacts.
End CoqLoad_9c1d66053c5a.
