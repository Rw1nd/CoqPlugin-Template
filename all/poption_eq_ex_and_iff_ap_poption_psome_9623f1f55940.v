(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_10_theories_Data_POption.v
   Target lemma: ap_poption_pure_binary_eq_pSome_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9623f1f55940.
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
Lemma ap_poption_pure_binary_eq_pSome_iff :
  forall (A B C : Type) (h : A -> B -> C)
    (ox : poption A) (oy : poption B) (z : C),
    ap_poption (ap_poption (pSome h) ox) oy = pSome z <->
    exists x y, ox = pSome x /\ oy = pSome y /\ h x y = z.
Proof.
  intros A B C h ox oy z.
  destruct ox as [x0|]; destruct oy as [y0|]; simpl.
  - split.
    + intro H.
      exists x0, y0.
      split; [reflexivity | split; [reflexivity | inversion H; reflexivity]].
    + intros [x [y [Hx [Hy Hz]]]].
      inversion Hx.
      inversion Hy.
      subst.
      subst.
      reflexivity.
  - split.
    + intro H.
      discriminate H.
    + intros [x [y [Hx [Hy Hz]]]].
      discriminate Hy.
  - split.
    + intro H.
      discriminate H.
    + intros [x [y [Hx [Hy Hz]]]].
      discriminate Hx.
  - split.
    + intro H.
      discriminate H.
    + intros [x [y [Hx [Hy Hz]]]].
      discriminate Hx.
Qed.

End CoqLoad_9623f1f55940.
