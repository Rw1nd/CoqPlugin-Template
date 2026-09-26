(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_9_theories_Data_Map_FMapPositive.v
   Target lemma: user_pmap_left_insert_xO
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_826d9d1bac96.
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
Lemma user_pmap_left_insert_xO :
  forall (T : Type) (p : positive) (v : T) (m : pmap T),
    pmap_left (pmap_insert (xO p) v m) = pmap_insert p v (pmap_left m).
Proof.
  reflexivity.
Qed.

End CoqLoad_826d9d1bac96.
