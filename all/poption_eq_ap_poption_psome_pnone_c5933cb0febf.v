(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_10_theories_Data_POption.v
   Target lemma: ap_poption_pure_ternary
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c5933cb0febf.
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
Lemma ap_poption_pure_ternary :
  forall (A B C D : Type) (h : A -> B -> C -> D)
    (ox : poption A) (oy : poption B) (oz : poption C),
    ap_poption (ap_poption (ap_poption (pSome h) ox) oy) oz =
    match ox, oy, oz with
    | pSome x, pSome y, pSome z => pSome (h x y z)
    | _, _, _ => pNone
    end.
Proof.
  intros A B C D h ox oy oz.
  destruct ox as [x|]; destruct oy as [y|]; destruct oz as [z|];
  reflexivity.
Qed.

End CoqLoad_c5933cb0febf.
