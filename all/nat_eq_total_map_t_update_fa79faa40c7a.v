(* Source: extracted_lemmas-gpt/VFA/VFA_14_Maps.v
   Target lemma: t_update_twice_eq_last
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fa79faa40c7a.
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


(* Extracted target lemma. *)
Lemma t_update_twice_eq_last :
  forall (A : Type) (m : total_map A) (x : nat) (v1 v2 : A),
    t_update (t_update m x v1) x v2 x = v2.
Proof.
  intros A m x v1 v2.
  apply t_update_eq.
Qed.

End CoqLoad_fa79faa40c7a.
