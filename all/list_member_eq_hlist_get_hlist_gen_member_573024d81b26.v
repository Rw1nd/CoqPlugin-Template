(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_gen_member_get
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_573024d81b26.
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
Lemma hlist_gen_member_get :
    forall ls a (m : member a ls) (fm : forall a, member a ls -> F a),
      hlist_get m (@hlist_gen_member iT F ls fm) = fm a m.
  Proof.
    intros ls a m.
    induction m; intros fm; simpl.
    - reflexivity.
    - apply IHm.
  Qed.

End HList_Get_GenMember.
End CoqLoad_573024d81b26.
