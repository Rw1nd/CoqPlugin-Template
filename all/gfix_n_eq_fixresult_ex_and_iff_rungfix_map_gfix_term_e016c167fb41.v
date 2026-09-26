(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_13_theories_Data_Monads_FuelMonad.v
   Target lemma: map_gfix_term_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e016c167fb41.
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


(* Extracted target lemma. *)
Lemma map_gfix_term_iff :
  forall (A B : Type) (f : A -> B) (g : GFix A) (n : N) (b : B),
    runGFix (map_gfix A B f g) n = Term b <->
    exists a, runGFix g n = Term a /\ b = f a.
Proof.
  intros A B f g n b.
  split.
  - intro H.
    unfold map_gfix in H.
    simpl in H.
    destruct (runGFix g n) eqn:Hg.
    + inversion H.
      subst.
      exists a.
      split.
      * reflexivity.
      * reflexivity.
    + discriminate H.
  - intros [a [Hg Hb]].
    subst b.
    unfold map_gfix.
    simpl.
    rewrite Hg.
    reflexivity.
Qed.

End CoqLoad_e016c167fb41.
