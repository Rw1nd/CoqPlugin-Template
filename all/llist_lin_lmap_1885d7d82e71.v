(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_23_theories_Data_LazyList.v
   Target lemma: lIn_lmap_sound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1885d7d82e71.
Require Import Coq.Lists.List.

Require Import Coq.Logic.FunctionalExtensionality.

Import ListNotations.

Set Implicit Arguments.

Lemma In_map_list :
  forall A B (f : A -> B) (x : A) (xs : list A),
    In x xs -> In (f x) (map f xs).
Proof.
  intros A B f x xs H.
  induction xs as [|a xs IH].
  - inversion H.
  - simpl in *. destruct H as [H | H].
    + subst. left. reflexivity.
    + right. apply IH. exact H.
Qed.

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

Lemma force_of_list :
  forall A (xs : list A),
    force (of_list xs) = xs.
Proof.
  intros A xs.
  induction xs as [|x xs IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma force_lmap :
  forall A B (f : A -> B) (l : llist A),
    force (lmap f l) = map f (force l).
Proof.
  intros A B f l.
  unfold lmap.
  apply force_of_list.
Qed.


(* Extracted target lemma. *)
Lemma lIn_lmap_sound :
  forall A B (f : A -> B) (x : A) (l : llist A),
    lIn x l -> lIn (f x) (lmap f l).
Proof.
  intros A B f x l H.
  unfold lIn in *.
  rewrite force_lmap.
  apply In_map_list.
  exact H.
Qed.

End CoqLoad_1885d7d82e71.
