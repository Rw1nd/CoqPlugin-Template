(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: singleton_mapsto_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_69ae928a3e4b.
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
Lemma singleton_mapsto_eq : forall k v,
    mapsto k v (singleton k v).
  Proof.
    intros k v.
    unfold singleton.
    apply mapsto_add_eq.
  Qed.

End MapFacts.
End CoqLoad_69ae928a3e4b.
