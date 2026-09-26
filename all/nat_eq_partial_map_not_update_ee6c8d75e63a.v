(* Source: extracted_lemmas-gpt/VFA/VFA_14_Maps.v
   Target lemma: update_permute
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ee6c8d75e63a.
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

Lemma total_map_extensionality :
  forall (A : Type) (m1 m2 : total_map A),
    (forall x : nat, m1 x = m2 x) ->
    m1 = m2.
Proof.
  intros A m1 m2 H.
  apply functional_extensionality.
  intro x.
  apply H.
Qed.

Theorem t_update_permute :
  forall (A : Type) (m : total_map A) (x1 x2 : nat) (v1 v2 : A),
    x1 <> x2 ->
    t_update (t_update m x2 v2) x1 v1 =
    t_update (t_update m x1 v1) x2 v2.
Proof.
  intros A m x1 x2 v1 v2 Hneq.
  apply total_map_extensionality.
  intro y.
  unfold t_update.
  destruct (Nat.eqb x1 y) eqn:Hx1;
  destruct (Nat.eqb x2 y) eqn:Hx2;
  try reflexivity.
  apply Nat.eqb_eq in Hx1.
  apply Nat.eqb_eq in Hx2.
  exfalso.
  apply Hneq.
  rewrite Hx1.
  symmetry.
  exact Hx2.
Qed.


(* Extracted target lemma. *)
Theorem update_permute :
  forall (A : Type) (m : partial_map A) (x1 x2 : nat) (v1 v2 : A),
    x1 <> x2 ->
    update (update m x2 v2) x1 v1 =
    update (update m x1 v1) x2 v2.
Proof.
  intros A m x1 x2 v1 v2 Hneq.
  unfold update.
  apply t_update_permute.
  exact Hneq.
Qed.

End CoqLoad_ee6c8d75e63a.
