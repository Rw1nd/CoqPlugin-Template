(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: map_ident_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_24ec95f84e05.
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

Definition lift_pred {A : Type} (P : A -> Prop) (x : ident A) : Prop :=
  P (unIdent x).

Definition lift_rel {A : Type} (R : A -> A -> Prop) (x y : ident A) : Prop :=
  R (unIdent x) (unIdent y).

Definition ident_eqb {A : Type} (eqb : A -> A -> bool) (x y : ident A) : bool :=
  eqb (unIdent x) (unIdent y).

Definition map_ident {A B : Type} (f : A -> B) (x : ident A) : ident B :=
  mkIdent (f (unIdent x)).


(* Extracted target lemma. *)
Lemma map_ident_ext :
  forall (A B : Type) (f g : A -> B),
    (forall a : A, f a = g a) ->
    forall x : ident A, map_ident f x = map_ident g x.
Proof.
  intros A B f g H [a].
  unfold map_ident.
  unfold unIdent.
  simpl.
  rewrite (H a).
  reflexivity.
Qed.

End CoqLoad_24ec95f84e05.
