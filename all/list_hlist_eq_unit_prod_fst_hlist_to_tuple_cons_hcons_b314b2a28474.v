(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_hlist_to_tuple_fst
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b314b2a28474.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_hlist_to_tuple_fst :
  forall p ps (x : p) (h : hlist (fun x : Type => x) ps),
    fst (@hlist_to_tuple (cons p ps) (Hcons x h)) = x.
Proof.
  reflexivity.
Qed.

End CoqLoad_b314b2a28474.
