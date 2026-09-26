(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: functor_fmap_id
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5046cfabd3a8.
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
Lemma functor_fmap_id :
  forall {T} (x : F T),
    fmap id x = x.
Proof.
  intros T x.
  apply fmap_id.
Qed.

End FunctorLawFacts.
End CoqLoad_5046cfabd3a8.
