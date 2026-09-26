(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_gen_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1fc47250073f.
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


(* Extracted target lemma. *)
Lemma hlist_gen_ext :
    forall ls,
      @hlist_gen iT F f ls = @hlist_gen iT F g ls.
  Proof.
    induction ls as [|x xs IH]; simpl.
    - reflexivity.
    - f_equal.
      + apply Hfg.
      + exact IH.
  Qed.

End HList_Gen_Ext.
End CoqLoad_1fc47250073f.
