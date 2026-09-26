(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_cases_Rec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a4b79af0e6ee.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_cases_Rec :
  forall ps (RecT : asFunc ps Type) (h : hlist (fun x : Type => x) ps) k,
    @cases ps RecT (@Rec ps h) k =
    k (const (applyF RecT (@hlist_to_tuple ps h))).
Proof.
  reflexivity.
Qed.

End CoqLoad_a4b79af0e6ee.
