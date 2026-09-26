(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_13_theories_Data_Monads_FuelMonad.v
   Target lemma: Term_injective
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dc030d6d38b6.
Require Import ExtLib.Structures.Monads.

Require Import BinPos.

Require Import ExtLib.Data.Monads.IdentityMonad.

Require Import BinNat.

Require Import FunctionalExtensionality.

Inductive FixResult (T : Type) : Type :=
| Term : T -> FixResult T
| Diverge : FixResult T.

Inductive GFix (T : Type) : Type :=
| mkGFix { runGFix : N -> FixResult T }.

Arguments Term {T} _.

Arguments Diverge {T}.

Arguments mkGFix {T} _.

Definition runGFix {T : Type} (g : GFix T) : N -> FixResult T :=
  match g with
  | mkGFix f => f
  end.


(* Extracted target lemma. *)
Lemma Term_injective :
  forall (T : Type) (x y : T),
    Term x = Term y ->
    x = y.
Proof.
  intros T x y H.
  inversion H.
  reflexivity.
Qed.

End CoqLoad_dc030d6d38b6.
