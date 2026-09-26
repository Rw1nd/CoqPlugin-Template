(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: singleton_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c78f9ec9e8d9.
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
Lemma singleton_unfold : forall k v,
    singleton k v = add k v empty.
  Proof.
    reflexivity.
  Qed.

End MapFacts.
End CoqLoad_c78f9ec9e8d9.
