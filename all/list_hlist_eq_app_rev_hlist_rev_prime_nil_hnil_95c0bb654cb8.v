(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_rev'_Hnil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_95c0bb654cb8.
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

End HList_Basic.

Section HList_Get_GenMember.

Context {iT : Type} {F : iT -> Type}.

End HList_Get_GenMember.

Section HList_Gen.

Context {iT : Type} {F : iT -> Type}.

Variable f : forall a : iT, F a.

End HList_Gen.

Section HList_Gen_Ext.

Context {iT : Type} {F : iT -> Type}.

Variables f g : forall a : iT, F a.

Hypothesis Hfg : forall a, f a = g a.

End HList_Gen_Ext.

Section HList_Map.

Context {iT : Type} {F G K : iT -> Type}.

End HList_Map.

Section HList_Map_Gen.

Context {iT : Type} {F G : iT -> Type}.

Variable f : forall a : iT, F a.

Variable ff : forall t : iT, F t -> G t.

End HList_Map_Gen.

Section HList_App_Split.

Context {iT : Type} {F : iT -> Type}.

End HList_App_Split.

Section HList_Rev_Basic.

Context {iT : Type} {F : iT -> Type}.


(* Extracted target lemma. *)
Lemma hlist_rev'_Hnil :
    forall ls' (acc : @hlist iT F ls'),
      @hlist_rev' iT F nil ls' Hnil acc = acc.
  Proof.
    reflexivity.
  Qed.

End HList_Rev_Basic.
End CoqLoad_95c0bb654cb8.
