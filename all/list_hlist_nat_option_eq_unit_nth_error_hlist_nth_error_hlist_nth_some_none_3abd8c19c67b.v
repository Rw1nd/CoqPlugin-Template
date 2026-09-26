(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_nth_error_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3abd8c19c67b.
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
End CoqLoad_3abd8c19c67b.
