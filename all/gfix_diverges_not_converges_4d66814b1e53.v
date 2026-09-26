(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_13_theories_Data_Monads_FuelMonad.v
   Target lemma: diverges_not_converges
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4d66814b1e53.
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

Definition converges_to (T : Type) (g : GFix T) (v : T) : Prop :=
  exists n, runGFix g n = Term v.

Definition converges (T : Type) (g : GFix T) : Prop :=
  exists v, converges_to T g v.

Definition diverges (T : Type) (g : GFix T) : Prop :=
  forall n, runGFix g n = Diverge.

Lemma diverges_not_converges_to :
  forall (T : Type) (g : GFix T) (v : T),
    diverges T g ->
    ~ converges_to T g v.
Proof.
  intros T g v Hd [n Hn].
  specialize (Hd n).
  rewrite Hd in Hn.
  discriminate Hn.
Qed.


(* Extracted target lemma. *)
Lemma diverges_not_converges :
  forall (T : Type) (g : GFix T),
    diverges T g ->
    ~ converges T g.
Proof.
  intros T g Hd [v Hv].
  eapply diverges_not_converges_to.
  - exact Hd.
  - exact Hv.
Qed.

End CoqLoad_4d66814b1e53.
