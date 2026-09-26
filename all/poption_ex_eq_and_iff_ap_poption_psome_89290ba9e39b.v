(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_10_theories_Data_POption.v
   Target lemma: ap_poption_is_some_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_89290ba9e39b.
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

Lemma ap_poption_eq_pSome_iff :
  forall (A B : Type) (mf : poption (A -> B)) (mx : poption A) (y : B),
    ap_poption mf mx = pSome y <->
    exists f x, mf = pSome f /\ mx = pSome x /\ f x = y.
Proof.
  intros A B mf mx y.
  destruct mf as [f0|]; destruct mx as [x0|]; simpl.
  - split.
    + intro H.
      exists f0, x0.
      split; [reflexivity | split; [reflexivity | inversion H; reflexivity]].
    + intros [f [x [Hf [Hx Hy]]]].
      inversion Hf.
      inversion Hx.
      subst.
      subst.
      reflexivity.
  - split.
    + intro H.
      discriminate H.
    + intros [f [x [Hf [Hx Hy]]]].
      discriminate Hx.
  - split.
    + intro H.
      discriminate H.
    + intros [f [x [Hf [Hx Hy]]]].
      discriminate Hf.
  - split.
    + intro H.
      discriminate H.
    + intros [f [x [Hf [Hx Hy]]]].
      discriminate Hf.
Qed.


(* Extracted target lemma. *)
Lemma ap_poption_is_some_iff :
  forall (A B : Type) (mf : poption (A -> B)) (mx : poption A),
    (exists y, ap_poption mf mx = pSome y) <->
    (exists f, mf = pSome f) /\ (exists x, mx = pSome x).
Proof.
  intros A B mf mx.
  split.
  - intros [y Hy].
    apply ap_poption_eq_pSome_iff in Hy.
    destruct Hy as [f [x [Hf [Hx Hy']]]].
    split.
    + exists f. exact Hf.
    + exists x. exact Hx.
  - intros [[f Hf] [x Hx]].
    subst.
    exists (f x).
    reflexivity.
Qed.

End CoqLoad_89290ba9e39b.
