(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_10_theories_Data_POption.v
   Target lemma: ap_poption_pure_binary_eq_pNone_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_373ac57918fa.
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
Lemma ap_poption_pure_binary_eq_pNone_iff :
  forall (A B C : Type) (h : A -> B -> C)
    (ox : poption A) (oy : poption B),
    ap_poption (ap_poption (pSome h) ox) oy = pNone <->
    ox = pNone \/ oy = pNone.
Proof.
  intros A B C h ox oy.
  destruct ox as [x|]; destruct oy as [y|]; simpl.
  - split; intro H.
    + discriminate H.
    + destruct H as [H | H].
      * discriminate H.
      * discriminate H.
  - split; intro H.
    + right. reflexivity.
    + reflexivity.
  - split; intro H.
    + left. reflexivity.
    + reflexivity.
  - split; intro H.
    + left. reflexivity.
    + reflexivity.
Qed.

End CoqLoad_373ac57918fa.
