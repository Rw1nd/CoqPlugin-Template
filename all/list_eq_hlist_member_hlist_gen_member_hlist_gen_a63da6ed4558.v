(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_gen_member_ignore
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a63da6ed4558.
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


(* Extracted target lemma. *)
Lemma hlist_gen_member_ignore :
    forall ls,
      @hlist_gen_member iT F ls (fun a _ => f a) = @hlist_gen iT F f ls.
  Proof.
    induction ls as [|x xs IH]; simpl.
    - reflexivity.
    - f_equal.
      + exact IH.
  Qed.

End HList_Gen.
End CoqLoad_a63da6ed4558.
