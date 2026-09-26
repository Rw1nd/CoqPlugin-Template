(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_10_theories_Data_POption.v
   Target lemma: ap_poption_interchange
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_737bcd86c6cb.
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


(* Extracted target lemma. *)
Lemma ap_poption_interchange :
  forall (A B : Type) (u : poption (A -> B)) (y : A),
    ap_poption u (pSome y) =
    ap_poption (pSome (fun f : A -> B => f y)) u.
Proof.
  intros A B u y.
  destruct u as [f|].
  - reflexivity.
  - reflexivity.
Qed.

End CoqLoad_737bcd86c6cb.
