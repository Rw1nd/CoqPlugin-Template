(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: contains_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_45db491e63b0.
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
Lemma contains_unfold : forall k (m : map),
    contains k m =
    match lookup k m with
    | None => false
    | Some _ => true
    end.
  Proof.
    reflexivity.
  Qed.

End MapFacts.
End CoqLoad_45db491e63b0.
