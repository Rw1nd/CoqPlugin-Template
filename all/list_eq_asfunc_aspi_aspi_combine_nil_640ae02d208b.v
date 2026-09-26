(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_asPi_combine_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_640ae02d208b.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_asPi_combine_nil :
  forall F G
         (a : asPi nil (fun App => F App -> G App))
         (b : asPi nil F),
    @asPi_combine nil F G a b = a b.
Proof.
  reflexivity.
Qed.

End CoqLoad_640ae02d208b.
