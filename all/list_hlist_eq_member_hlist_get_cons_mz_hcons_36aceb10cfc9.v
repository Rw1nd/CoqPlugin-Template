(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_get_MZ
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_36aceb10cfc9.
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
Lemma hlist_get_MZ :
    forall a ls (x : F a) (xs : @hlist iT F ls),
      hlist_get (MZ a ls) (Hcons x xs) = x.
  Proof.
    reflexivity.
  Qed.

End HList_Get_GenMember.
End CoqLoad_36aceb10cfc9.
