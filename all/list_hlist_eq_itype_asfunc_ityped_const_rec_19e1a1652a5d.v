(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_itypeD_Rec_const
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_19e1a1652a5d.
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

Lemma generic_itypeD_Rec :
  forall ps (h : hlist (fun x : Type => x) ps) F,
    @itypeD ps (@Rec ps h) F = const (applyF F (@hlist_to_tuple ps h)).
Proof.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma generic_itypeD_Rec_const :
  forall ps (h : hlist (fun x : Type => x) ps) (T : Type),
    @itypeD ps (@Rec ps h) (const T) = const T.
Proof.
  intros.
  rewrite generic_itypeD_Rec.
  rewrite generic_applyF_const.
  reflexivity.
Qed.

End CoqLoad_19e1a1652a5d.
