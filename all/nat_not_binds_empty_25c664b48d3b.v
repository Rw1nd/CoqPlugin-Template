(* Source: extracted_lemmas-gpt/VFA/VFA_14_Maps.v
   Target lemma: empty_not_binds
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_25c664b48d3b.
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

Definition binds {A : Type} (m : partial_map A) (x : nat) : Prop :=
  exists v : A, m x = Some v.


(* Extracted target lemma. *)
Lemma empty_not_binds :
  forall (A : Type) (x : nat),
    ~ binds (empty (A:=A)) x.
Proof.
  intros A x [v H].
  unfold empty, t_empty in H.
  discriminate H.
Qed.

End CoqLoad_25c664b48d3b.
