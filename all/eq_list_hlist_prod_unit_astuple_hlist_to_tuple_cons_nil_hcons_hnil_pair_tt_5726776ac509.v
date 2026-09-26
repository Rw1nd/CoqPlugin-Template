(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_hlist_to_tuple_singleton
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5726776ac509.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_hlist_to_tuple_singleton :
  forall p (x : p),
    @hlist_to_tuple (cons p nil) (Hcons x Hnil) = (x, tt).
Proof.
  reflexivity.
Qed.

End CoqLoad_5726776ac509.
