(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_69_theories_Core_CmpDec.v
   Target lemma: eq_pair_equivalence
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2fde2a757633.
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

End ComparatorCompleteness.

Section PairBasicLemmas.

Context {T U : Type}.

Context (eqt : T -> T -> Prop).

Context (ltt : T -> T -> Prop).

Context (equ : U -> U -> Prop).

Context (ltu : U -> U -> Prop).

End PairBasicLemmas.

Section PairEqualityProperties.

Context {T U : Type}.

Context (eqt : T -> T -> Prop).

Context (equ : U -> U -> Prop).

Hypothesis eqt_refl : Reflexive eqt.

Hypothesis eqt_sym : Symmetric eqt.

Hypothesis eqt_trans : Transitive eqt.

Hypothesis equ_refl : Reflexive equ.

Hypothesis equ_sym : Symmetric equ.

Hypothesis equ_trans : Transitive equ.

Lemma eq_pair_refl :
    Reflexive (eq_pair eqt equ).
  Proof.
    intros [x u].
    split.
    - apply eqt_refl.
    - apply equ_refl.
  Qed.

Lemma eq_pair_sym :
    Symmetric (eq_pair eqt equ).
  Proof.
    intros [x u] [y v] [H1 H2].
    split.
    - apply eqt_sym.
      exact H1.
    - apply equ_sym.
      exact H2.
  Qed.

Lemma eq_pair_trans :
    Transitive (eq_pair eqt equ).
  Proof.
    intros [x u] [y v] [z w] [H1 H2] [H3 H4].
    split.
    - eapply eqt_trans; eauto.
    - eapply equ_trans; eauto.
  Qed.


(* Extracted target lemma. *)
Theorem eq_pair_equivalence :
    Equivalence (eq_pair eqt equ).
  Proof.
    split.
    - apply eq_pair_refl.
    - apply eq_pair_sym.
    - apply eq_pair_trans.
  Qed.

End PairEqualityProperties.
End CoqLoad_2fde2a757633.
