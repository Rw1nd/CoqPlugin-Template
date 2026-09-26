(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_get_MN
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7ec2c6b4a82d.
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


(* Extracted target lemma. *)
Lemma hlist_get_MN :
    forall a b ls (m : member a ls) (x : F b) (xs : @hlist iT F ls),
      hlist_get (MN b m) (Hcons x xs) = hlist_get m xs.
  Proof.
    reflexivity.
  Qed.

End HList_Get_GenMember.
End CoqLoad_7ec2c6b4a82d.
