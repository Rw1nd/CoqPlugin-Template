(* Source: extracted_lemmas-gpt/VFA/VFA_14_Maps.v
   Target lemma: update_empty_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d86905c4d39e.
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

Lemma apply_empty :
  forall (A : Type) (x : nat),
    (empty (A:=A)) x = None.
Proof.
  intros A x.
  unfold empty, t_empty.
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


(* Extracted target lemma. *)
Lemma update_empty_neq :
  forall (A : Type) (x y : nat) (v : A),
    x <> y ->
    update (empty (A:=A)) x v y = None.
Proof.
  intros A x y v Hneq.
  rewrite update_neq by exact Hneq.
  apply apply_empty.
Qed.

End CoqLoad_d86905c4d39e.
