(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_9_theories_Data_Map_FMapPositive.v
   Target lemma: user_fmap_pmap_comp
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c6f936f73bd7.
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

Lemma user_pmap_lookup_fmap_pmap :
  forall (T U : Type) (f : T -> U) (p : positive) (m : pmap T),
    pmap_lookup p (@fmap_pmap T U f m) = fmap f (pmap_lookup p m).
Proof.
  induction p; intros m.
  - destruct m; simpl; try reflexivity; apply IHp.
  - destruct m; simpl; try reflexivity; apply IHp.
  - destruct m; simpl; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma user_fmap_pmap_comp :
  forall (T U V : Type) (f : T -> U) (g : U -> V) (m : pmap T),
    user_pmap_equiv
      (@fmap_pmap U V g (@fmap_pmap T U f m))
      (@fmap_pmap T V (fun x => g (f x)) m).
Proof.
  intros T U V f g m p.
  repeat rewrite user_pmap_lookup_fmap_pmap.
  destruct (pmap_lookup p m); simpl; reflexivity.
Qed.

End CoqLoad_c6f936f73bd7.
