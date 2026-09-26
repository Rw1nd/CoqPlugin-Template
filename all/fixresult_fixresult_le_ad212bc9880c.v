(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_13_theories_Data_Monads_FuelMonad.v
   Target lemma: FixResult_le_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ad212bc9880c.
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

Lemma FixResult_le_Term_inv :
  forall (T : Type) (v : T) (r : FixResult T),
    FixResult_le (Term v) r ->
    r = Term v.
Proof.
  intros T v r H.
  inversion H.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma FixResult_le_trans :
  forall (T : Type) (r1 r2 r3 : FixResult T),
    FixResult_le r1 r2 ->
    FixResult_le r2 r3 ->
    FixResult_le r1 r3.
Proof.
  intros T r1 r2 r3 H12 H23.
  destruct H12.
  - constructor.
  - apply FixResult_le_Term_inv in H23.
    subst.
    constructor.
Qed.

End CoqLoad_ad212bc9880c.
