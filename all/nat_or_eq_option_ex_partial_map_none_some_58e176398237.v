(* Source: extracted_lemmas-gpt/VFA/VFA_14_Maps.v
   Target lemma: partial_map_lookup_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_58e176398237.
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


(* Extracted target lemma. *)
Lemma partial_map_lookup_cases :
  forall (A : Type) (m : partial_map A) (x : nat),
    m x = None \/ exists v : A, m x = Some v.
Proof.
  intros A m x.
  destruct (m x) as [v|] eqn:H.
  - right.
    exists v.
    (* In this branch, `m x` has already been unfolded to `Some v`,
       so the goal becomes `Some v = Some v`. *)
    reflexivity.
  - left.
    (* In this branch, `m x` has already been unfolded to `None`,
       so the goal becomes `None = None`. *)
    reflexivity.
Qed.

End CoqLoad_58e176398237.
