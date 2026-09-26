(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_9_theories_Data_Map_FMapPositive.v
   Target lemma: user_Pos_succ_not_1
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_153e3401824e.
Require Import ExtLib.Structures.Maps.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Data.Option.

Require Import ExtLib.Data.Positive.

Require Import ExtLib.Tactics.Cases.

Require Import ExtLib.Data.Map.FMapPositive.

Require Import Coq.PArith.PArith.

Require Import Coq.Lists.List.

Import ListNotations.

Set Implicit Arguments.

Definition user_pmap_equiv {T : Type} (m1 m2 : pmap T) : Prop :=
  forall p : positive, pmap_lookup p m1 = pmap_lookup p m2.

Fixpoint user_from_list_acc {T : Type} (acc : pmap T) (i : positive) (ls : list T) : pmap T :=
  match ls with
  | nil => acc
  | x :: xs => user_from_list_acc (pmap_insert i x acc) (Pos.succ i) xs
  end.


(* Extracted target lemma. *)
Lemma user_Pos_succ_not_1 :
  forall p : positive, Pos.succ p <> 1%positive.
Proof.
  intros [p|p|]; simpl; discriminate.
Qed.

End CoqLoad_153e3401824e.
