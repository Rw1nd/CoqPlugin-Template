(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_hlist_to_tuple_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d8e3c21ab73b.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_hlist_to_tuple_eq :
  forall ps (h1 h2 : hlist (fun x : Type => x) ps),
    h1 = h2 ->
    @hlist_to_tuple ps h1 = @hlist_to_tuple ps h2.
Proof.
  intros.
  subst.
  reflexivity.
Qed.

End CoqLoad_d8e3c21ab73b.
