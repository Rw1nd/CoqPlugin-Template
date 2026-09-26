(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_applyF_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1cd22fe40d64.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_applyF_cons :
  forall p ps T (f : asFunc (cons p ps) T) (x : p) (t : asTuple ps),
    applyF f (x, t) = applyF (f x) t.
Proof.
  reflexivity.
Qed.

End CoqLoad_1cd22fe40d64.
