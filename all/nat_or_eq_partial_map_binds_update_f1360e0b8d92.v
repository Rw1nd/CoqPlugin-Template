(* Source: extracted_lemmas-gpt/VFA/VFA_14_Maps.v
   Target lemma: binds_update_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f1360e0b8d92.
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

Lemma nat_eq_decidable : forall x y : nat, x = y \/ x <> y.
Proof.
  intros x y.
  destruct (Nat.eqb x y) eqn:Hxy.
  - left.
    apply Nat.eqb_eq.
    exact Hxy.
  - right.
    intro Heq.
    subst.
    rewrite Nat.eqb_refl in Hxy.
    discriminate Hxy.
Qed.

Lemma nat_neq_sym : forall x y : nat, x <> y -> y <> x.
Proof.
  intros x y Hneq Heq.
  apply Hneq.
  symmetry.
  exact Heq.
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

Definition binds {A : Type} (m : partial_map A) (x : nat) : Prop :=
  exists v : A, m x = Some v.


(* Extracted target lemma. *)
Lemma binds_update_inv :
  forall (A : Type) (m : partial_map A) (x y : nat) (v : A),
    binds (update m x v) y ->
    y = x \/ binds m y.
Proof.
  intros A m x y v [w H].
  destruct (nat_eq_decidable y x) as [Heq|Hneq].
  - left.
    exact Heq.
  - right.
    exists w.
    rewrite update_neq in H.
    + exact H.
    + apply nat_neq_sym.
      exact Hneq.
Qed.

End CoqLoad_f1360e0b8d92.
