(* Source: extracted_lemmas-gpt/VFA/VFA_14_Maps.v
   Target lemma: nat_eq_decidable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9cddcbb5354d.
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

End CoqLoad_9cddcbb5354d.
