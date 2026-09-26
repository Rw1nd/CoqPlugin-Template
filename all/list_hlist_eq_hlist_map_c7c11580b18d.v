(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_map_comp
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c7c11580b18d.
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


(* Extracted target lemma. *)
Lemma hlist_map_comp :
    forall (ff : forall t, F t -> G t) (gg : forall t, G t -> K t)
           ls (hl : @hlist iT F ls),
      @hlist_map iT G K gg ls (@hlist_map iT F G ff ls hl) =
      @hlist_map iT F K (fun t x => gg t (ff t x)) ls hl.
  Proof.
    intros ff gg ls hl.
    induction hl as [|x xs hd tl IH]; simpl.
    - reflexivity.
    - rewrite IH. reflexivity.
  Qed.

End HList_Map.
End CoqLoad_c7c11580b18d.
