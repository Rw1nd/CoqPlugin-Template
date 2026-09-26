(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_9_theories_Data_Map_FMapPositive.v
   Target lemma: user_pmap_here_insert_xH
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_885e209ade9b.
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
Lemma user_pmap_here_insert_xH :
  forall (T : Type) (v : T) (m : pmap T),
    pmap_here (pmap_insert xH v m) = Some v.
Proof.
  reflexivity.
Qed.

End CoqLoad_885e209ade9b.
