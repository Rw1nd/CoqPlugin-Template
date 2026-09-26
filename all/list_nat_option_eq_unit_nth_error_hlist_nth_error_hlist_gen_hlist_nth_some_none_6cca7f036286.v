(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_nth_error_hlist_gen
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6cca7f036286.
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

Lemma hlist_nth_error_spec :
    forall ls (h : @hlist iT F ls) n,
      match nth_error ls n as z return Prop with
      | None => hlist_nth_error h n = None
      | Some _ => hlist_nth_error h n = Some (hlist_nth h n)
      end.
  Proof.
    intros ls h.
    induction h as [|a ls x xs IH]; intros [|n]; simpl.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - apply IH.
  Qed.

End HList_Basic.

Section HList_Get_GenMember.

Context {iT : Type} {F : iT -> Type}.

End HList_Get_GenMember.

Section HList_Gen.

Context {iT : Type} {F : iT -> Type}.

Variable f : forall a : iT, F a.


(* Extracted target lemma. *)
Lemma hlist_nth_error_hlist_gen :
    forall ls n,
      match nth_error ls n as z return Prop with
      | None => @hlist_nth_error iT F ls (@hlist_gen iT F f ls) n = None
      | Some _ =>
          @hlist_nth_error iT F ls (@hlist_gen iT F f ls) n =
          Some (@hlist_nth iT F ls (@hlist_gen iT F f ls) n)
      end.
  Proof.
    intros ls n.
    exact (hlist_nth_error_spec (@hlist_gen iT F f ls) n).
  Qed.

End HList_Gen.
End CoqLoad_6cca7f036286.
