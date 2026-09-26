(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_13_theories_Data_Monads_FuelMonad.v
   Target lemma: gfix_eq_extensional
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ca637b668c24.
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

Inductive FixResult_le (T : Type) : FixResult T -> FixResult T -> Prop :=
| FixResult_le_Diverge : forall r, FixResult_le T Diverge r
| FixResult_le_Term : forall v, FixResult_le T (Term v) (Term v).

Arguments FixResult_le {T} _ _.

Definition gfix_eq (T : Type) (g h : GFix T) : Prop :=
  forall n, runGFix g n = runGFix h n.


(* Extracted target lemma. *)
Lemma gfix_eq_extensional :
  forall (T : Type) (g h : GFix T),
    gfix_eq T g h ->
    g = h.
Proof.
  intros T [fg] [fh] Heq.
  simpl in Heq.
  assert (fg = fh).
  {
    apply functional_extensionality.
    intro n.
    apply Heq.
  }
  subst.
  reflexivity.
Qed.

End CoqLoad_ca637b668c24.
