(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_9_theories_Data_Map_FMapPositive.v
   Target lemma: user_pmap_equiv_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9492bebec911.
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
Lemma user_pmap_equiv_sym :
  forall (T : Type) (m1 m2 : pmap T),
    user_pmap_equiv m1 m2 ->
    user_pmap_equiv m2 m1.
Proof.
  intros T m1 m2 H p.
  symmetry.
  apply H.
Qed.

End CoqLoad_9492bebec911.
