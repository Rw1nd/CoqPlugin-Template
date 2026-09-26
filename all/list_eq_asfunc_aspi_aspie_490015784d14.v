(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_asPiE_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_490015784d14.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_asPiE_eq :
  forall ps F
         (G1 G2 : forall x : forall U : Type, asFunc ps U -> U, F x),
    G1 = G2 ->
    @asPiE ps F G1 = @asPiE ps F G2.
Proof.
  intros.
  subst.
  reflexivity.
Qed.

End CoqLoad_490015784d14.
