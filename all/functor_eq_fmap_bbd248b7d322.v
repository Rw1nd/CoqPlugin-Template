(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: functor_fmap_bi_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bbd248b7d322.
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
Lemma functor_fmap_bi_eq :
  forall {T U} (f g : T -> U) (x y : F T),
    f = g ->
    x = y ->
    fmap f x = fmap g y.
Proof.
  intros T U f g x y Hfg Hxy.
  subst.
  reflexivity.
Qed.

End FunctorLawFacts.
End CoqLoad_bbd248b7d322.
