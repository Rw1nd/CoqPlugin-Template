(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_13_theories_Data_Monads_FuelMonad.v
   Target lemma: Term_not_Diverge
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a5ded953cbfc.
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
Lemma Term_not_Diverge :
  forall (T : Type) (x : T),
    Term x <> (@Diverge T).
Proof.
  intros T x H.
  discriminate H.
Qed.

End CoqLoad_a5ded953cbfc.
