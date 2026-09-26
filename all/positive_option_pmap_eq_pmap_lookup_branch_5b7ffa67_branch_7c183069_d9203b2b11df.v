(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_9_theories_Data_Map_FMapPositive.v
   Target lemma: user_pmap_lookup_branch
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d9203b2b11df.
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

Lemma user_pmap_left_Branch :
  forall (T : Type) (o : option T) (l r : pmap T),
    pmap_left (Branch o l r) = l.
Proof.
  reflexivity.
Qed.

Lemma user_pmap_right_Branch :
  forall (T : Type) (o : option T) (l r : pmap T),
    pmap_right (Branch o l r) = r.
Proof.
  reflexivity.
Qed.

Lemma user_pmap_here_branch :
  forall (T : Type) (o : option T) (l r : pmap T),
    pmap_here (branch o l r) = o.
Proof.
  intros T o l r.
  destruct o; destruct l; destruct r; reflexivity.
Qed.

Lemma user_pmap_left_branch :
  forall (T : Type) (o : option T) (l r : pmap T),
    pmap_left (branch o l r) = l.
Proof.
  intros T o l r.
  destruct o; destruct l; destruct r; reflexivity.
Qed.

Lemma user_pmap_right_branch :
  forall (T : Type) (o : option T) (l r : pmap T),
    pmap_right (branch o l r) = r.
Proof.
  intros T o l r.
  destruct o; destruct l; destruct r; reflexivity.
Qed.

Lemma user_pmap_lookup_xH_here :
  forall (T : Type) (m : pmap T),
    pmap_lookup xH m = pmap_here m.
Proof.
  intros T m.
  destruct m; reflexivity.
Qed.

Lemma user_pmap_lookup_left :
  forall (T : Type) (p : positive) (m : pmap T),
    pmap_lookup p (pmap_left m) = pmap_lookup (xO p) m.
Proof.
  intros T p m.
  induction p; simpl; destruct m; reflexivity.
Qed.

Lemma user_pmap_lookup_right :
  forall (T : Type) (p : positive) (m : pmap T),
    pmap_lookup p (pmap_right m) = pmap_lookup (xI p) m.
Proof.
  intros T p m.
  induction p; simpl; destruct m; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma user_pmap_lookup_branch :
  forall (T : Type) (p : positive) (o : option T) (l r : pmap T),
    pmap_lookup p (branch o l r) = pmap_lookup p (Branch o l r).
Proof.
  intros T p o l r.
  destruct p as [p0 | p0 |].
  - (* xI *)
    rewrite <- user_pmap_lookup_right with (p := p0) (m := branch o l r).
    rewrite <- user_pmap_lookup_right with (p := p0) (m := Branch o l r).
    rewrite user_pmap_right_branch.
    rewrite user_pmap_right_Branch.
    reflexivity.
  - (* xO *)
    rewrite <- user_pmap_lookup_left with (p := p0) (m := branch o l r).
    rewrite <- user_pmap_lookup_left with (p := p0) (m := Branch o l r).
    rewrite user_pmap_left_branch.
    rewrite user_pmap_left_Branch.
    reflexivity.
  - (* xH *)
    rewrite user_pmap_lookup_xH_here.
    rewrite user_pmap_here_branch.
    simpl.
    reflexivity.
Qed.

End CoqLoad_d9203b2b11df.
