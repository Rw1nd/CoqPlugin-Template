(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_69_theories_Core_CmpDec.v
   Target lemma: lt_pair_asym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_804ddeaedabb.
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

End PairEqualityProperties.

Section PairOrderIrrefl.

Context {T U : Type}.

Context (eqt : T -> T -> Prop).

Context (ltt : T -> T -> Prop).

Context (equ : U -> U -> Prop).

Context (ltu : U -> U -> Prop).

Hypothesis ltt_irrefl : forall x : T, ~ ltt x x.

Hypothesis ltu_irrefl : forall u : U, ~ ltu u u.

End PairOrderIrrefl.

Section PairOrderAsymmetry.

Context {T U : Type}.

Context (eqt : T -> T -> Prop).

Context (ltt : T -> T -> Prop).

Context (equ : U -> U -> Prop).

Context (ltu : U -> U -> Prop).

Hypothesis eqt_sym : Symmetric eqt.

Hypothesis ltt_asym : forall x y : T, ltt x y -> ~ ltt y x.

Hypothesis ltu_asym : forall u v : U, ltu u v -> ~ ltu v u.

Hypothesis eqt_not_ltt : forall x y : T, eqt x y -> ~ ltt x y.


(* Extracted target lemma. *)
Lemma lt_pair_asym :
    forall p q : T * U,
      lt_pair eqt ltt ltu p q ->
      ~ lt_pair eqt ltt ltu q p.
  Proof.
    intros [x u] [y v] Hpq Hqp.
    destruct Hpq as [Hxy | [Heqxy Huv]];
    destruct Hqp as [Hyx | [Heqyx Hvu]].
    - exact ((@ltt_asym x y Hxy) Hyx).
    - pose proof (@eqt_sym y x Heqyx) as Heqxy_sym.
      pose proof (@eqt_not_ltt x y Heqxy_sym) as Hcontra.
      exact (Hcontra Hxy).
    - pose proof (@eqt_sym x y Heqxy) as Heqyx_sym.
      pose proof (@eqt_not_ltt y x Heqyx_sym) as Hcontra.
      exact (Hcontra Hyx).
    - exact ((@ltu_asym u v Huv) Hvu).
  Qed.

End PairOrderAsymmetry.
End CoqLoad_804ddeaedabb.
