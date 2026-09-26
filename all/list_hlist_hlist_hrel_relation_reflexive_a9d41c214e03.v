(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_hrel_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a9d41c214e03.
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

End HList_Rev_Basic.

Section HList_Erase.

Context {A B : Type}.

End HList_Erase.

Section HList_Erase_Gen.

Context {A B : Type}.

Variable f : A -> B.

End HList_Erase_Gen.

Section HList_Nth_Accessors.

Context {iT : Type} {F : iT -> Type}.

End HList_Nth_Accessors.

Section HList_Forall.

Context {iT : Type} {P : iT -> Prop}.

End HList_Forall.

Section HList_Equiv.

Context {iT : Type} {F : iT -> Type} {eqv : forall t, relation (F t)}.

Hypothesis eqv_refl : forall t, Reflexive (@eqv t).

Hypothesis eqv_sym : forall t, Symmetric (@eqv t).

Hypothesis eqv_trans : forall t, Transitive (@eqv t).

End HList_Equiv.

Section HList_HRel.

Context {iT : Type} {F G : iT -> Type} {R : forall t, F t -> G t -> Prop}.

End HList_HRel.

Section HList_HRel_Refl.

Context {iT : Type} {F : iT -> Type} {R : forall t, relation (F t)}.

Hypothesis Rrefl : forall t, Reflexive (@R t).


(* Extracted target lemma. *)
Lemma hlist_hrel_refl :
    forall ls (h : @hlist iT F ls),
      @hlist_hrel iT F F R ls h h.
  Proof.
    intros ls h.
    induction h as [|x xs hd tl IH].
    - constructor.
    - constructor.
      + apply Rrefl.
      + exact IH.
  Qed.

End HList_HRel_Refl.
End CoqLoad_a9d41c214e03.
