(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: functor_fmap_id_function
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_be60083df616.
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
Lemma functor_fmap_id_function :
  forall {T},
    fmap (@id T) = (fun x : F T => x).
Proof.
  intros T.
  apply functional_extensionality.
  intro x.
  change (fmap id x = x).
  apply fmap_id.
Qed.

End FunctorLawFacts.
End CoqLoad_be60083df616.
