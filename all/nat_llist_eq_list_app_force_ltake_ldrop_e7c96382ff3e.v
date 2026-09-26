(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_23_theories_Data_LazyList.v
   Target lemma: force_ltake_ldrop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e7c96382ff3e.
Require Import Coq.Lists.List.

Require Import Coq.Logic.FunctionalExtensionality.

Import ListNotations.

Set Implicit Arguments.

Lemma firstn_skipn_decomp :
  forall A (n : nat) (xs : list A),
    firstn n xs ++ skipn n xs = xs.
Proof.
  intros A n xs.
  revert xs.
  induction n as [|n IH].
  - intros [|x xs]; reflexivity.
  - intros [|x xs].
    + reflexivity.
    + simpl. rewrite IH. reflexivity.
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

Lemma force_ltake :
  forall A (n : nat) (l : llist A),
    force (ltake n l) = firstn n (force l).
Proof.
  intros A n l.
  unfold ltake.
  apply force_of_list.
Qed.

Lemma force_ldrop :
  forall A (n : nat) (l : llist A),
    force (ldrop n l) = skipn n (force l).
Proof.
  intros A n l.
  unfold ldrop.
  apply force_of_list.
Qed.


(* Extracted target lemma. *)
Lemma force_ltake_ldrop :
  forall A (n : nat) (l : llist A),
    force (ltake n l) ++ force (ldrop n l) = force l.
Proof.
  intros A n l.
  rewrite force_ltake.
  rewrite force_ldrop.
  apply firstn_skipn_decomp.
Qed.

End CoqLoad_e7c96382ff3e.
