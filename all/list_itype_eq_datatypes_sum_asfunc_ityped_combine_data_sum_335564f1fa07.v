(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_itypeD_Sum
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_335564f1fa07.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_itypeD_Sum :
  forall ps (a b : itype ps) F,
    @itypeD ps (@Sum ps a b) F =
    combine sum ps (@itypeD ps a F) (@itypeD ps b F).
Proof.
  reflexivity.
Qed.

End CoqLoad_335564f1fa07.
