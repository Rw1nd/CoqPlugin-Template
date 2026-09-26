(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_nth_0
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_36ee2cf95d34.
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
Lemma hlist_nth_0 :
    forall a ls (x : F a) (xs : @hlist iT F ls),
      hlist_nth (Hcons x xs) 0 = x.
  Proof.
    reflexivity.
  Qed.

End HList_Basic.
End CoqLoad_36ee2cf95d34.
