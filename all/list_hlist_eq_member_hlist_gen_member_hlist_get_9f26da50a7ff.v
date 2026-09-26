(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_gen_member_eta
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9f26da50a7ff.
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
Lemma hlist_gen_member_eta :
    forall ls (h : @hlist iT F ls),
      @hlist_gen_member iT F ls (fun a m => hlist_get m h) = h.
  Proof.
    intros ls h.
    induction h as [|x xs hd tl IH]; simpl.
    - reflexivity.
    - f_equal.
      + exact IH.
  Qed.

End HList_Get_GenMember.
End CoqLoad_9f26da50a7ff.
