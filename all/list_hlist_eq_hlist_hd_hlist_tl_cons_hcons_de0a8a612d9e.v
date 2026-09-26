(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: hlist_eta
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_de0a8a612d9e.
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
Lemma hlist_eta :
    forall a ls (h : @hlist iT F (a :: ls)),
      Hcons (hlist_hd h) (hlist_tl h) = h.
  Proof.
    intros a ls h.
    exact (eq_sym (ExtLib.Data.HList.hlist_eta (F := F) (ls := a :: ls) h)).
  Qed.

End HList_Basic.
End CoqLoad_de0a8a612d9e.
