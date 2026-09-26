(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_applyF_const_hlist_to_tuple
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fe0206bba3e3.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.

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


(* Extracted target lemma. *)
Lemma generic_applyF_const_hlist_to_tuple :
  forall ps T (x : T) (h : hlist (fun x : Type => x) ps),
    applyF (const x : asFunc ps T) (@hlist_to_tuple ps h) = x.
Proof.
  intros.
  apply generic_applyF_const.
Qed.

End CoqLoad_fe0206bba3e3.
