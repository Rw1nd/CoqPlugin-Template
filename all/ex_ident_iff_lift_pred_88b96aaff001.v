(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_87_theories_Data_Monads_IdentityMonad.v
   Target lemma: lift_pred_exists_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_88b96aaff001.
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
Lemma lift_pred_exists_iff :
  forall (A : Type) (P : A -> Prop),
    (exists x : ident A, lift_pred P x) <-> (exists a : A, P a).
Proof.
  intros A P.
  split.
  - intros [x H].
    destruct x as [a].
    simpl in H.
    exists a.
    exact H.
  - intros [a H].
    exists (mkIdent a).
    exact H.
Qed.

End CoqLoad_88b96aaff001.
