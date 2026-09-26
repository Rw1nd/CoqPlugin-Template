(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_hlist_to_tuple_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_db7bb16e4703.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_hlist_to_tuple_cons :
  forall p ps (x : p) (h : hlist (fun x : Type => x) ps),
    @hlist_to_tuple (cons p ps) (Hcons x h) = (x, @hlist_to_tuple ps h).
Proof.
  reflexivity.
Qed.

End CoqLoad_db7bb16e4703.
