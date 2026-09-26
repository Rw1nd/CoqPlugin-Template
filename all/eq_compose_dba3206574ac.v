(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: compose_assoc_fun
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dba3206574ac.
From Coq.Relations Require Import Relations.

Require Import ExtLib.Data.Fun.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.FunctorLaws.

Require Import Coq.Logic.FunctionalExtensionality.


(* Extracted target lemma. *)
Lemma compose_assoc_fun :
  forall {A B C D} (f : A -> B) (g : B -> C) (h : C -> D),
    compose h (compose g f) = compose (compose h g) f.
Proof.
  intros A B C D f g h.
  apply functional_extensionality.
  intro x.
  reflexivity.
Qed.

End CoqLoad_dba3206574ac.
