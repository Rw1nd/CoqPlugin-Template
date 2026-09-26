(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: lift_pred_forall_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_499493803af3.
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


(* Extracted target lemma. *)
Lemma lift_pred_forall_iff :
  forall (A : Type) (P : A -> Prop),
    (forall x : ident A, lift_pred P x) <-> (forall a : A, P a).
Proof.
  intros A P.
  split.
  - intros H a.
    specialize (H (mkIdent a)).
    exact H.
  - intros H x.
    destruct x as [a].
    simpl.
    apply H.
Qed.

End CoqLoad_499493803af3.
