(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: functor_fmap_nested_compose
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_90b330751de3.
From Coq.Relations Require Import Relations.

Require Import ExtLib.Data.Fun.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.FunctorLaws.

Require Import Coq.Logic.FunctionalExtensionality.

Section FunctorLawFacts.

Context {F : Type -> Type}.

Context {Functor_F : Functor F}.

Context {FunctorLaws_F : FunctorLaws Functor_F}.


(* Extracted target lemma. *)
Lemma functor_fmap_nested_compose :
  forall {A B C D} (f : A -> B) (g : B -> C) (h : C -> D) (x : F A),
    fmap (compose h g) (fmap f x) = fmap h (fmap g (fmap f x)).
Proof.
  intros A B C D f g h x.
  apply fmap_compose.
Qed.

End FunctorLawFacts.
End CoqLoad_90b330751de3.
