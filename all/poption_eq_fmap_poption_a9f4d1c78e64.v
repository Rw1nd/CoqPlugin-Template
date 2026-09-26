(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_10_theories_Data_POption.v
   Target lemma: fmap_poption_composition
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a9f4d1c78e64.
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
Lemma fmap_poption_composition :
  forall (A B C : Type) (f : A -> B) (g : B -> C) (x : poption A),
    fmap_poption (fun a => g (f a)) x =
    fmap_poption g (fmap_poption f x).
Proof.
  intros A B C f g x.
  destruct x as [a|].
  - reflexivity.
  - reflexivity.
Qed.

End CoqLoad_a9f4d1c78e64.
