(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_9_theories_Data_Map_FMapPositive.v
   Target lemma: user_branch_Empty_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_405ff09fb0bc.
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

Lemma user_branch_eq_Empty :
  forall (T : Type) (o : option T) (l r : pmap T),
    branch o l r = @pmap_empty T ->
    o = None /\ l = @pmap_empty T /\ r = @pmap_empty T.
Proof.
  intros T o l r H.
  destruct o; destruct l; destruct r; simpl in H; try discriminate.
  repeat split; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma user_branch_Empty_iff :
  forall (T : Type) (o : option T) (l r : pmap T),
    branch o l r = @pmap_empty T <->
    o = None /\ l = @pmap_empty T /\ r = @pmap_empty T.
Proof.
  intros T o l r.
  split.
  - apply user_branch_eq_Empty.
  - intros [Ho [Hl Hr]].
    subst.
    reflexivity.
Qed.

End CoqLoad_405ff09fb0bc.
