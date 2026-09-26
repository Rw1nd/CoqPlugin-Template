(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_82_theories_Structures_FunctorLaws.v
   Target lemma: compose_id_right_fun
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e6766703d2fc.
From Coq.Relations Require Import Relations.

Require Import ExtLib.Data.Fun.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.FunctorLaws.

Require Import Coq.Logic.FunctionalExtensionality.


(* Extracted target lemma. *)
Lemma compose_id_right_fun :
  forall {A B} (f : A -> B),
    compose id f = f.
Proof.
  intros A B f.
  apply functional_extensionality.
  intro x.
  reflexivity.
Qed.

End CoqLoad_e6766703d2fc.
