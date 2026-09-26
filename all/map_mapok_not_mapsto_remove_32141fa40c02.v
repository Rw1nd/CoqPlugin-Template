(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: mapsto_remove_neq_forward
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_32141fa40c02.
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
Lemma mapsto_remove_neq_forward : forall k k' v' (m : map),
    ~ R k k' ->
    mapsto k' v' m ->
    mapsto k' v' (remove k m).
  Proof.
    intros k k' v' m Hneq Hm.
    apply (proj1 (@mapsto_remove_neq K V map R M MO m k k' Hneq v')).
    exact Hm.
  Qed.

End MapFacts.
End CoqLoad_32141fa40c02.
