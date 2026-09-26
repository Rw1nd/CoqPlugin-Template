(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: map_ident_injective
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4cd7b265a0dd.
Require Import ExtLib.Structures.Monad.

Inductive ident (A : Type) : Type :=
| mkIdent { unIdent : A }.

Arguments mkIdent {A} _.

(* Some Coq versions don't expose the constructor field as a projection automatically.
   Define it explicitly so the rest of this file is version-stable. *)
Definition unIdent {A : Type} (x : ident A) : A :=
  match x with
  | mkIdent a => a
  end.

Lemma mkIdent_injective :
  forall (A : Type) (a b : A),
    mkIdent a = mkIdent b ->
    a = b.
Proof.
  intros A a b H.
  inversion H.
  reflexivity.
Qed.

Definition lift_pred {A : Type} (P : A -> Prop) (x : ident A) : Prop :=
  P (unIdent x).

Definition lift_rel {A : Type} (R : A -> A -> Prop) (x y : ident A) : Prop :=
  R (unIdent x) (unIdent y).

Definition ident_eqb {A : Type} (eqb : A -> A -> bool) (x y : ident A) : bool :=
  eqb (unIdent x) (unIdent y).

Definition map_ident {A B : Type} (f : A -> B) (x : ident A) : ident B :=
  mkIdent (f (unIdent x)).


(* Extracted target lemma. *)
Lemma map_ident_injective :
  forall (A B : Type) (f : A -> B),
    (forall a b : A, f a = f b -> a = b) ->
    forall x y : ident A, map_ident f x = map_ident f y -> x = y.
Proof.
  intros A B f Hf [a] [b] H.
  unfold map_ident, unIdent in H.
  simpl in H.
  apply mkIdent_injective in H.
  apply Hf in H.
  subst.
  reflexivity.
Qed.

End CoqLoad_4cd7b265a0dd.
