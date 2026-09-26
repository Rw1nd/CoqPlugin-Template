(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_9_theories_Data_Map_FMapPositive.v
   Target lemma: user_pmap_lookup_fmap_pmap
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b73c042af099.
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


(* Extracted target lemma. *)
Lemma user_pmap_lookup_fmap_pmap :
  forall (T U : Type) (f : T -> U) (p : positive) (m : pmap T),
    pmap_lookup p (@fmap_pmap T U f m) = fmap f (pmap_lookup p m).
Proof.
  induction p; intros m.
  - destruct m; simpl; try reflexivity; apply IHp.
  - destruct m; simpl; try reflexivity; apply IHp.
  - destruct m; simpl; reflexivity.
Qed.

End CoqLoad_b73c042af099.
