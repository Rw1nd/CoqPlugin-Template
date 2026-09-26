(* Source: extracted_lemmas-gpt/VFA/VFA_14_Maps.v
   Target lemma: update_idem
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cfc1c9ea953d.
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

Theorem t_update_shadow :
  forall (A : Type) (m : total_map A) (x : nat) (v1 v2 : A),
    t_update (t_update m x v1) x v2 = t_update m x v2.
Proof.
  intros A m x v1 v2.
  apply total_map_extensionality.
  intro y.
  unfold t_update.
  destruct (Nat.eqb x y).
  - reflexivity.
  - reflexivity.
Qed.

Theorem update_shadow :
  forall (A : Type) (m : partial_map A) (x : nat) (v1 v2 : A),
    update (update m x v1) x v2 = update m x v2.
Proof.
  intros A m x v1 v2.
  unfold update.
  apply t_update_shadow.
Qed.


(* Extracted target lemma. *)
Theorem update_idem :
  forall (A : Type) (m : partial_map A) (x : nat) (v : A),
    update (update m x v) x v = update m x v.
Proof.
  intros A m x v.
  apply update_shadow.
Qed.

End CoqLoad_cfc1c9ea953d.
