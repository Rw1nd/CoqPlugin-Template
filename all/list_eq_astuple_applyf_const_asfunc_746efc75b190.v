(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_applyF_const
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_746efc75b190.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_applyF_const :
  forall ps T (x : T) (t : asTuple ps),
    applyF (const x : asFunc ps T) t = x.
Proof.
  induction ps as [| p ps IH]; intros T x t; simpl in *.
  - reflexivity.
  - destruct t as [y t].
    simpl.
    apply IH.
Qed.

End CoqLoad_746efc75b190.
