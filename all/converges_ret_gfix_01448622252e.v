(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_13_theories_Data_Monads_FuelMonad.v
   Target lemma: converges_ret_gfix
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_01448622252e.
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

Definition ret_gfix (A : Type) (x : A) : GFix A :=
  mkGFix (fun _ => Term x).

Definition diverge_gfix (A : Type) : GFix A :=
  mkGFix (fun _ => Diverge).

Definition map_gfix (A B : Type) (f : A -> B) (g : GFix A) : GFix B :=
  mkGFix (fun n => map_fixresult A B f (runGFix g n)).

Definition bind_gfix (A B : Type) (g : GFix A) (k : A -> GFix B) : GFix B :=
  mkGFix (fun n => bind_fixresult A B (runGFix g n) (fun x => runGFix (k x) n)).

Definition monotone_result (T : Type) (g : GFix T) : Prop :=
  forall n m, (n <= m)%N -> FixResult_le (runGFix g n) (runGFix g m).

Lemma converges_to_ret_gfix :
  forall (A : Type) (x : A),
    converges_to A (ret_gfix A x) x.
Proof.
  intros A x.
  exists 0%N.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma converges_ret_gfix :
  forall (A : Type) (x : A),
    converges A (ret_gfix A x).
Proof.
  intros A x.
  exists x.
  apply converges_to_ret_gfix.
Qed.

End CoqLoad_01448622252e.
