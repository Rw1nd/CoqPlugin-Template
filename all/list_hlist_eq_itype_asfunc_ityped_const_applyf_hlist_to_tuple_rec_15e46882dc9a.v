(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_itypeD_Rec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_15e46882dc9a.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_itypeD_Rec :
  forall ps (h : hlist (fun x : Type => x) ps) F,
    @itypeD ps (@Rec ps h) F = const (applyF F (@hlist_to_tuple ps h)).
Proof.
  reflexivity.
Qed.

End CoqLoad_15e46882dc9a.
