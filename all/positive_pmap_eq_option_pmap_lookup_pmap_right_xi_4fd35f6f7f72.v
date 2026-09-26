(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_9_theories_Data_Map_FMapPositive.v
   Target lemma: user_pmap_lookup_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4fd35f6f7f72.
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
Lemma user_pmap_lookup_right :
  forall (T : Type) (p : positive) (m : pmap T),
    pmap_lookup p (pmap_right m) = pmap_lookup (xI p) m.
Proof.
  intros T p m.
  induction p; simpl; destruct m; reflexivity.
Qed.

End CoqLoad_4fd35f6f7f72.
