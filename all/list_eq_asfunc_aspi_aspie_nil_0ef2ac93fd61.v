(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_asPiE_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0ef2ac93fd61.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_asPiE_nil :
  forall F (G : forall x : forall U : Type, asFunc nil U -> U, F x),
    @asPiE nil F G = G (fun U x => x).
Proof.
  reflexivity.
Qed.

End CoqLoad_0ef2ac93fd61.
