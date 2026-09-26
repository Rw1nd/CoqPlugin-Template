(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_nth_error_None
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3ae5e9c0c2a5.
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
Lemma hlist_nth_error_None :
    forall ls (h : @hlist iT F ls) n,
      nth_error ls n = None ->
      hlist_nth_error h n = None.
  Proof.
    intros ls h.
    induction h as [|a ls x xs IH]; intros n Hnth.
    - simpl. reflexivity.
    - simpl in Hnth.
      destruct n as [|n']; simpl in Hnth; simpl.
      + discriminate.
      + apply IH. exact Hnth.
  Qed.

End HList_Basic.
End CoqLoad_3ae5e9c0c2a5.
