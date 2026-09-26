(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: unIdent_map_ident
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5c9e44aadd5b.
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
Lemma unIdent_map_ident :
  forall (A B : Type) (f : A -> B) (x : ident A),
    unIdent (map_ident f x) = f (unIdent x).
Proof.
  intros A B f x.
  reflexivity.
Qed.

End CoqLoad_5c9e44aadd5b.
