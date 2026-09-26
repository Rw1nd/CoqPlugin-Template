(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_hd_Hcons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9944a89bc45d.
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
Lemma hlist_hd_Hcons :
    forall a ls (x : F a) (xs : @hlist iT F ls),
      hlist_hd (Hcons x xs) = x.
  Proof.
    reflexivity.
  Qed.

End HList_Basic.
End CoqLoad_9944a89bc45d.
