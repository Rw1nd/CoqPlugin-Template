(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_gen_member_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c83147086b12.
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
Lemma hlist_gen_member_ext :
    forall ls (f g : forall a, member a ls -> F a),
      (forall a (m : member a ls), f a m = g a m) ->
      @hlist_gen_member iT F ls f = @hlist_gen_member iT F ls g.
  Proof.
    induction ls as [|x xs IH]; intros f g Hfg; simpl.
    - reflexivity.
    - f_equal.
      + apply Hfg.
      + apply IH.
        intros a m.
        apply Hfg.
  Qed.

End HList_Get_GenMember.
End CoqLoad_c83147086b12.
