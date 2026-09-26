(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_13_theories_Data_Monads_FuelMonad.v
   Target lemma: bind_fixresult_assoc
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e4511e9c2b96.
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

Definition map_fixresult (A B : Type) (f : A -> B) (r : FixResult A) : FixResult B :=
  match r with
  | Term x => Term (f x)
  | Diverge => Diverge
  end.

Definition bind_fixresult (A B : Type) (r : FixResult A) (k : A -> FixResult B) : FixResult B :=
  match r with
  | Term x => k x
  | Diverge => Diverge
  end.


(* Extracted target lemma. *)
Lemma bind_fixresult_assoc :
  forall (A B C : Type) (r : FixResult A)
         (k : A -> FixResult B) (h : B -> FixResult C),
    bind_fixresult B C (bind_fixresult A B r k) h =
    bind_fixresult A C r (fun x => bind_fixresult B C (k x) h).
Proof.
  intros A B C r k h.
  destruct r.
  - reflexivity.
  - reflexivity.
Qed.

End CoqLoad_e4511e9c2b96.
