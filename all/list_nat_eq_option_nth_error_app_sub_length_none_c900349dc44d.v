(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_30_theories_Data_HList.v
   Target lemma: nth_error_app_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c900349dc44d.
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
Theorem nth_error_app_right :
  forall (T : Type) (l l' : list T) n,
    nth_error l n = None ->
    nth_error (l ++ l') n = nth_error l' (n - length l).
Proof.
  intros T l l' n Hnth.
  exact (eq_sym (cast2 l l' n Hnth)).
Qed.

End CoqLoad_c900349dc44d.
