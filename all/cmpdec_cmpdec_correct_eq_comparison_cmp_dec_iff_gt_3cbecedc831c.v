(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_69_theories_Core_CmpDec.v
   Target lemma: cmp_dec_gt_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3cbecedc831c.
Require Import Coq.Bool.Bool.

Require Import Coq.Classes.RelationClasses.

Require Import ExtLib.Tactics.Consider.

Set Implicit Arguments.

Class CmpDec (T : Type) (equ : T -> T -> Prop) (ltu : T -> T -> Prop) : Type := {
  cmp_dec : T -> T -> comparison
}.

Inductive cmp_case (P Q R : Prop) : comparison -> Prop :=
| CaseEq : P -> cmp_case P Q R Eq
| CaseLt : Q -> cmp_case P Q R Lt
| CaseGt : R -> cmp_case P Q R Gt.

Class CmpDec_Correct (T : Type) (equ : T -> T -> Prop) (ltu : T -> T -> Prop)
  (ED : @CmpDec T equ ltu) : Prop := {
  cmp_dec_correct :
    forall x y : T,
      match @cmp_dec T equ ltu ED x y with
      | Eq => equ x y
      | Lt => ltu x y
      | Gt => ltu y x
      end
}.

Arguments cmp_dec {T equ ltu} {_} _ _.

Arguments cmp_dec_correct {T equ ltu ED} {_} _ _.

Section PairDefinitions.

Context {T U : Type}.

Context (eqt : T -> T -> Prop).

Context (ltt : T -> T -> Prop).

Context (equ : U -> U -> Prop).

Context (ltu : U -> U -> Prop).

Definition eq_pair (a b : T * U) : Prop :=
    eqt (fst a) (fst b) /\ equ (snd a) (snd b).

Definition lt_pair (a b : T * U) : Prop :=
    ltt (fst a) (fst b) \/ eqt (fst a) (fst b) /\ ltu (snd a) (snd b).

End PairDefinitions.

Arguments eq_pair {T U} eqt equ a b.

Arguments lt_pair {T U} eqt ltt ltu a b.

Section PairProjectionLemmas.

Context {T U : Type}.

End PairProjectionLemmas.

Section CmpCaseLemmas.

End CmpCaseLemmas.

Section ComparatorSoundness.

Context {T : Type}.

Context {equ ltu : T -> T -> Prop}.

Context {ED : @CmpDec T equ ltu}.

Context {EDC : @CmpDec_Correct T equ ltu ED}.

Lemma cmp_dec_gt_sound :
    forall x y : T, cmp_dec x y = Gt -> ltu y x.
  Proof.
    intros x y Hcmp.
    pose proof (@cmp_dec_correct T equ ltu ED EDC x y) as H.
    rewrite Hcmp in H.
    exact H.
  Qed.

End ComparatorSoundness.

Section ComparatorCompleteness.

Context {T : Type}.

Context {equ ltu : T -> T -> Prop}.

Context {ED : @CmpDec T equ ltu}.

Context {EDC : @CmpDec_Correct T equ ltu ED}.

Hypothesis cmp_eq_complete :
    forall x y : T, equ x y -> cmp_dec x y = Eq.

Hypothesis cmp_lt_complete :
    forall x y : T, ltu x y -> cmp_dec x y = Lt.

Hypothesis cmp_gt_complete :
    forall x y : T, ltu y x -> cmp_dec x y = Gt.


(* Extracted target lemma. *)
Lemma cmp_dec_gt_iff :
    forall x y : T, cmp_dec x y = Gt <-> ltu y x.
  Proof.
    intros x y.
    split.
    - apply cmp_dec_gt_sound.
    - apply cmp_gt_complete.
  Qed.

End ComparatorCompleteness.
End CoqLoad_3cbecedc831c.
