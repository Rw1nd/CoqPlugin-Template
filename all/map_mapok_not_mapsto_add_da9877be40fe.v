(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: mapsto_add_neq_backward
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_da9877be40fe.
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
Lemma mapsto_add_neq_backward : forall k v k' v' (m : map),
    ~ R k k' ->
    mapsto k' v' (add k v m) ->
    mapsto k' v' m.
  Proof.
    intros k v k' v' m Hneq Hm.
    apply (proj2 (@mapsto_add_neq K V map R M MO m k v k' Hneq v')).
    exact Hm.
  Qed.

End MapFacts.
End CoqLoad_da9877be40fe.
