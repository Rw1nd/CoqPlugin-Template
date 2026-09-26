(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_hlist_to_tuple_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_28d6d905c268.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_hlist_to_tuple_nil :
  @hlist_to_tuple nil Hnil = tt.
Proof.
  reflexivity.
Qed.

End CoqLoad_28d6d905c268.
