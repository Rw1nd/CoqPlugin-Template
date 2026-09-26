(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_asPi_combine_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a336b64986eb.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_asPi_combine_cons :
  forall p ps F G
         (a : asPi (cons p ps) (fun App => F App -> G App))
         (b : asPi (cons p ps) F)
         (x : p),
    @asPi_combine (cons p ps) F G a b x =
    @asPi_combine ps
      (fun App => F (fun U f => App U (f x)))
      (fun App => G (fun U f => App U (f x)))
      (a x) (b x).
Proof.
  reflexivity.
Qed.

End CoqLoad_a336b64986eb.
