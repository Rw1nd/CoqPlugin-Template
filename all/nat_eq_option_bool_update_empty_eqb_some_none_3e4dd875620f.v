(* Source: extracted_lemmas-gpt/VFA/VFA_14_Maps.v
   Target lemma: update_empty_apply
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3e4dd875620f.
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
Lemma update_empty_apply :
  forall (A : Type) (x y : nat) (v : A),
    update (empty (A:=A)) x v y = if Nat.eqb x y then Some v else None.
Proof.
  intros A x y v.
  unfold update, empty, t_update, t_empty.
  reflexivity.
Qed.

End CoqLoad_3e4dd875620f.
