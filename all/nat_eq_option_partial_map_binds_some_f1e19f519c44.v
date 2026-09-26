(* Source: extracted_lemmas-gpt/VFA/VFA_14_Maps.v
   Target lemma: binds_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f1e19f519c44.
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
Lemma binds_intro :
  forall (A : Type) (m : partial_map A) (x : nat) (v : A),
    m x = Some v ->
    binds m x.
Proof.
  intros A m x v H.
  unfold binds.
  exists v.
  exact H.
Qed.

End CoqLoad_f1e19f519c44.
