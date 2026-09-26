(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_applyF_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bfaee2c77908.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_applyF_eq :
  forall ps T (f g : asFunc ps T) (t u : asTuple ps),
    f = g ->
    t = u ->
    applyF f t = applyF g u.
Proof.
  intros.
  subst.
  reflexivity.
Qed.

End CoqLoad_bfaee2c77908.
