(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_nth_error_Some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cb885dd5f607.
From Coq Require Import List PeanoNat.

Require Import Relations RelationClasses.

Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Data.SigT.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.ListNth.

Require Import ExtLib.Data.Option.

Require Import ExtLib.Tactics.

Require Import Coq.Classes.Morphisms.

Require Import ExtLib.Data.HList.

Set Implicit Arguments.

Generalizable All Variables.

Import ListNotations.

Section HList_Basic.

Context {iT : Type} {F : iT -> Type}.


(* Extracted target lemma. *)
Lemma hlist_nth_error_Some :
    forall ls (h : @hlist iT F ls) n t,
      nth_error ls n = Some t ->
      hlist_nth_error h n = Some (hlist_nth h n).
  Proof.
    intros ls h.
    induction h as [|a ls x xs IH]; intros n t Hnth.
    - destruct n; simpl in Hnth; discriminate.
    - simpl in Hnth.
      destruct n as [|n']; simpl in Hnth; simpl.
      + inversion Hnth; subst; reflexivity.
      + eapply IH. exact Hnth.
  Qed.

End HList_Basic.
End CoqLoad_cb885dd5f607.
