(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_applyF_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1b73228550ac.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_applyF_nil :
  forall T (f : asFunc nil T),
    applyF f tt = f.
Proof.
  reflexivity.
Qed.

End CoqLoad_1b73228550ac.
