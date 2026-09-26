(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_10_theories_Data_POption.v
   Target lemma: fmap_poption_is_some_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6f7b6daa12ed.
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

Lemma fmap_poption_eq_pSome_iff :
  forall (A B : Type) (f : A -> B) (x : poption A) (y : B),
    fmap_poption f x = pSome y <->
    exists a, x = pSome a /\ f a = y.
Proof.
  intros A B f x y.
  destruct x as [a|]; simpl.
  - split.
    + intro H.
      exists a.
      split.
      * reflexivity.
      * inversion H.
        reflexivity.
    + intros [a' [Hx Hy]].
      inversion Hx.
      subst.
      subst.
      reflexivity.
  - split.
    + intro H.
      discriminate H.
    + intros [a [Hx Hy]].
      discriminate Hx.
Qed.


(* Extracted target lemma. *)
Lemma fmap_poption_is_some_iff :
  forall (A B : Type) (f : A -> B) (x : poption A),
    (exists y, fmap_poption f x = pSome y) <->
    exists a, x = pSome a.
Proof.
  intros A B f x.
  split.
  - intros [y Hy].
    apply fmap_poption_eq_pSome_iff in Hy.
    destruct Hy as [a [Hx Hy']].
    exists a.
    exact Hx.
  - intros [a Hx].
    subst.
    exists (f a).
    reflexivity.
Qed.

End CoqLoad_6f7b6daa12ed.
