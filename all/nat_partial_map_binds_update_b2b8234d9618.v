(* Source: extracted_lemmas-gpt/VFA/VFA_14_Maps.v
   Target lemma: binds_update_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b2b8234d9618.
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

Lemma t_update_eq :
  forall (A : Type) (m : total_map A) (x : nat) (v : A),
    t_update m x v x = v.
Proof.
  intros A m x v.
  unfold t_update.
  rewrite Nat.eqb_refl.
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

Definition binds {A : Type} (m : partial_map A) (x : nat) : Prop :=
  exists v : A, m x = Some v.


(* Extracted target lemma. *)
Lemma binds_update_eq :
  forall (A : Type) (m : partial_map A) (x : nat) (v : A),
    binds (update m x v) x.
Proof.
  intros A m x v.
  unfold binds.
  exists v.
  apply update_eq.
Qed.

End CoqLoad_b2b8234d9618.
