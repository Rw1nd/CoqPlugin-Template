(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: compose_id_left_fun
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_639910e08db5.
From Coq.Relations Require Import Relations.

Require Import ExtLib.Data.Fun.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.FunctorLaws.

Require Import Coq.Logic.FunctionalExtensionality.


(* Extracted target lemma. *)
Lemma compose_id_left_fun :
  forall {A B} (f : A -> B),
    compose f id = f.
Proof.
  intros A B f.
  apply functional_extensionality.
  intro x.
  reflexivity.
Qed.

End CoqLoad_639910e08db5.
