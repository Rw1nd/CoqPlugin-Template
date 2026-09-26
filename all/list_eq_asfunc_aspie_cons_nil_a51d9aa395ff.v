(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_asPiE_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a51d9aa395ff.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_asPiE_cons :
  forall p ps F
         (G : forall x : forall U : Type, asFunc (cons p ps) U -> U, F x)
         (x : p),
    @asPiE (cons p ps) F G x =
    @asPiE ps
      (fun x' => F (fun U f => x' U (f x)))
      (fun x' => G (fun U f => x' U (f x))).
Proof.
  reflexivity.
Qed.

End CoqLoad_a51d9aa395ff.
