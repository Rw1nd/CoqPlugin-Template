(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_10_theories_Data_POption.v
   Target lemma: fmap_poption_none_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c36488815a50.
Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.Applicative.

Require Import ExtLib.Tactics.Injection.

Set Implicit Arguments.

Inductive poption (T : Type) : Type :=
| pSome : T -> poption T
| pNone : poption T.

Arguments pSome {T} _.

Arguments pNone {T}.

Definition fmap_poption {T U : Type} (f : T -> U) (x : poption T) : poption U :=
  match x with
  | pNone => pNone
  | pSome x => pSome (f x)
  end.

Definition ap_poption {T U : Type} (f : poption (T -> U)) (x : poption T) : poption U :=
  match f, x with
  | pSome f, pSome x => pSome (f x)
  | _, _ => pNone
  end.

Definition Functor_poption : Functor poption :=
  {| fmap := @fmap_poption |}.

Global Existing Instance Functor_poption.

Definition Applicative_poption : Applicative poption :=
  {| pure := @pSome; ap := @ap_poption |}.

Global Existing Instance Applicative_poption.

Definition pcompose {A B C : Type} (g : B -> C) (f : A -> B) (x : A) : C :=
  g (f x).

Lemma fmap_poption_eq_pNone_iff :
  forall (A B : Type) (f : A -> B) (x : poption A),
    fmap_poption f x = pNone <-> x = pNone.
Proof.
  intros A B f x.
  destruct x as [a|]; simpl.
  - split; intro H.
    + discriminate H.
    + discriminate H.
  - split; intro H.
    + reflexivity.
    + reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma fmap_poption_none_inv :
  forall (A B : Type) (f : A -> B) (x : poption A),
    fmap_poption f x = pNone ->
    x = pNone.
Proof.
  intros A B f x H.
  apply fmap_poption_eq_pNone_iff in H.
  exact H.
Qed.

End CoqLoad_c36488815a50.
