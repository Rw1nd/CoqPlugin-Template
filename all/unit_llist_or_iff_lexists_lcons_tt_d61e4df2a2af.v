(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_23_theories_Data_LazyList.v
   Target lemma: lExists_lcons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d61e4df2a2af.
Require Import Coq.Lists.List.

Require Import Coq.Logic.FunctionalExtensionality.

Import ListNotations.

Set Implicit Arguments.

Inductive llist (A : Type) : Type :=
| lnil : llist A
| lcons : A -> (unit -> llist A) -> llist A.

Arguments lnil {A}.

Arguments lcons {A} _ _.

Unset Guard Checking.

Fixpoint force {A} (l : llist A) : list A :=
  match l with
  | lnil => []
  | lcons a b => a :: force (b tt)
  end.

Set Guard Checking.

Fixpoint of_list {A} (xs : list A) : llist A :=
  match xs with
  | [] => lnil
  | x :: xs' => lcons x (fun _ => of_list xs')
  end.

Definition obs_eq {A} (l1 l2 : llist A) : Prop :=
  force l1 = force l2.

Definition llength {A} (l : llist A) : nat :=
  length (force l).

Definition lnth_error {A} (l : llist A) (n : nat) : option A :=
  nth_error (force l) n.

Definition lIn {A} (x : A) (l : llist A) : Prop :=
  In x (force l).

Definition lForall {A} (P : A -> Prop) (l : llist A) : Prop :=
  Forall P (force l).

Definition lExists {A} (P : A -> Prop) (l : llist A) : Prop :=
  Exists P (force l).

Definition lNoDup {A} (l : llist A) : Prop :=
  NoDup (force l).

Definition lprefix {A} (n : nat) (l : llist A) : list A :=
  firstn n (force l).

Definition lmap {A B} (f : A -> B) (l : llist A) : llist B :=
  of_list (map f (force l)).

Definition lappend {A} (l1 l2 : llist A) : llist A :=
  of_list (force l1 ++ force l2).

Definition lfilter {A} (p : A -> bool) (l : llist A) : llist A :=
  of_list (filter p (force l)).

Definition ltake {A} (n : nat) (l : llist A) : llist A :=
  of_list (firstn n (force l)).

Definition ldrop {A} (n : nat) (l : llist A) : llist A :=
  of_list (skipn n (force l)).


(* Extracted target lemma. *)
Lemma lExists_lcons :
  forall A (P : A -> Prop) (a : A) (b : unit -> llist A),
    lExists P (lcons a b) <-> P a \/ lExists P (b tt).
Proof.
  intros A P a b.
  unfold lExists.
  simpl.
  split.
  - intro H.
    inversion H. subst.
    + left. assumption.
    + right. assumption.
  - intro H.
    destruct H as [Ha | Ht].
    + constructor. exact Ha.
    + constructor 2. exact Ht.
Qed.

End CoqLoad_d61e4df2a2af.
