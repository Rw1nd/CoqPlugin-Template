(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_asPi_combine_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_201bf2cbe81d.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_asPi_combine_eq :
  forall ps F G
         (a a' : asPi ps (fun App => F App -> G App))
         (b b' : asPi ps F),
    a = a' ->
    b = b' ->
    @asPi_combine ps F G a b = @asPi_combine ps F G a' b'.
Proof.
  intros.
  subst.
  reflexivity.
Qed.

End CoqLoad_201bf2cbe81d.
