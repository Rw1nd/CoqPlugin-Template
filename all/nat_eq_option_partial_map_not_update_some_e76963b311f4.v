(* Source: extracted_lemmas-gpt/VFA/VFA_14_Maps.v
   Target lemma: update_eq_after_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e76963b311f4.
From Stdlib Require Import Bool.

From Stdlib Require Import FunctionalExtensionality.

From VFA Require Import Perm.

Definition total_map (A : Type) : Type := nat -> A.

Definition t_empty {A : Type} (v : A) : total_map A :=
  fun _ => v.

Definition t_update {A : Type} (m : total_map A) (x : nat) (v : A) : total_map A :=
  fun x' => if Nat.eqb x x' then v else m x'.

Definition partial_map (A : Type) : Type := total_map (option A).

Definition empty {A : Type} : partial_map A := t_empty None.

Definition update {A : Type} (m : partial_map A) (x : nat) (v : A) : partial_map A :=
  t_update m x (Some v).

Definition examplemap := t_update (t_update (t_empty false) 1 false) 3 true.

Lemma nat_eqb_neq : forall x y : nat, x <> y -> Nat.eqb x y = false.
Proof.
  intros x y Hneq.
  destruct (Nat.eqb x y) eqn:Hxy.
  - apply Nat.eqb_eq in Hxy.
    contradiction.
  - reflexivity.
Qed.

Lemma nat_neq_sym : forall x y : nat, x <> y -> y <> x.
Proof.
  intros x y Hneq Heq.
  apply Hneq.
  symmetry.
  exact Heq.
Qed.

Lemma t_update_eq :
  forall (A : Type) (m : total_map A) (x : nat) (v : A),
    t_update m x v x = v.
Proof.
  intros A m x v.
  unfold t_update.
  rewrite Nat.eqb_refl.
  reflexivity.
Qed.

Lemma t_update_neq :
  forall (A : Type) (m : total_map A) (x y : nat) (v : A),
    x <> y ->
    t_update m x v y = m y.
Proof.
  intros A m x y v Hneq.
  unfold t_update.
  rewrite nat_eqb_neq by exact Hneq.
  reflexivity.
Qed.

Lemma update_eq :
  forall (A : Type) (m : partial_map A) (x : nat) (v : A),
    update m x v x = Some v.
Proof.
  intros A m x v.
  unfold update.
  apply t_update_eq.
Qed.

Lemma update_neq :
  forall (A : Type) (m : partial_map A) (x y : nat) (v : A),
    x <> y ->
    update m x v y = m y.
Proof.
  intros A m x y v Hneq.
  unfold update.
  apply t_update_neq.
  exact Hneq.
Qed.


(* Extracted target lemma. *)
Lemma update_eq_after_neq :
  forall (A : Type) (m : partial_map A) (x1 x2 : nat) (v1 v2 : A),
    x1 <> x2 ->
    update (update m x1 v1) x2 v2 x1 = Some v1.
Proof.
  intros A m x1 x2 v1 v2 Hneq.
  rewrite update_neq.
  - apply update_eq.
  - apply nat_neq_sym.
    exact Hneq.
Qed.

End CoqLoad_e76963b311f4.
