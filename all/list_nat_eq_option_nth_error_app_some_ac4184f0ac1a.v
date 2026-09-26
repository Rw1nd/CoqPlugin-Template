(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: nth_error_app_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ac4184f0ac1a.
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


(* Extracted target lemma. *)
Theorem nth_error_app_left :
  forall (T : Type) (l l' : list T) n v,
    nth_error l n = Some v ->
    nth_error (l ++ l') n = Some v.
Proof.
  intros T l l' n v Hnth.
  exact (eq_sym (cast1 l l' n Hnth)).
Qed.

End CoqLoad_ac4184f0ac1a.
