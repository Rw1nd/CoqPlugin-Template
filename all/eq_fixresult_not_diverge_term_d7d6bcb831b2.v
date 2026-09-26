(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_13_theories_Data_Monads_FuelMonad.v
   Target lemma: Diverge_not_Term
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d7d6bcb831b2.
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
Lemma Diverge_not_Term :
  forall (T : Type) (x : T),
    (@Diverge T) <> Term x.
Proof.
  intros T x H.
  discriminate H.
Qed.

End CoqLoad_d7d6bcb831b2.
