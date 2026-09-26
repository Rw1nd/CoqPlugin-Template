(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_69_theories_Core_CmpDec.v
   Target lemma: cmp_dec_pair_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ef14f3386fa8.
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

End PairOrderAsymmetry.

Section PairOrderTransitivity.

Context {T U : Type}.

Context (eqt : T -> T -> Prop).

Context (ltt : T -> T -> Prop).

Context (equ : U -> U -> Prop).

Context (ltu : U -> U -> Prop).

Hypothesis eqt_trans : Transitive eqt.

Hypothesis ltt_trans : Transitive ltt.

Hypothesis ltu_trans : Transitive ltu.

Hypothesis ltt_eqt_left_trans :
    forall x y z : T, eqt x y -> ltt y z -> ltt x z.

Hypothesis ltt_eqt_right_trans :
    forall x y z : T, ltt x y -> eqt y z -> ltt x z.

End PairOrderTransitivity.

Section PairOrderIncompatibility.

Context {T U : Type}.

Context (eqt : T -> T -> Prop).

Context (ltt : T -> T -> Prop).

Context (equ : U -> U -> Prop).

Context (ltu : U -> U -> Prop).

Hypothesis eqt_not_ltt : forall x y : T, eqt x y -> ~ ltt x y.

Hypothesis equ_not_ltu : forall u v : U, equ u v -> ~ ltu u v.

End PairOrderIncompatibility.

Section PairOrderReduction.

Context {T U : Type}.

Context (eqt : T -> T -> Prop).

Context (ltt : T -> T -> Prop).

Context (equ : U -> U -> Prop).

Context (ltu : U -> U -> Prop).

Hypothesis eqt_not_ltt : forall x y : T, eqt x y -> ~ ltt x y.

End PairOrderReduction.

Section PairOrderRespectLeft.

Context {T U : Type}.

Context (eqt : T -> T -> Prop).

Context (ltt : T -> T -> Prop).

Context (equ : U -> U -> Prop).

Context (ltu : U -> U -> Prop).

Hypothesis eqt_sym : Symmetric eqt.

Hypothesis eqt_trans : Transitive eqt.

Hypothesis ltt_eqt_respect_left :
    forall x x' y : T, eqt x x' -> ltt x y -> ltt x' y.

Hypothesis ltu_equ_respect_left :
    forall u u' v : U, equ u u' -> ltu u v -> ltu u' v.

End PairOrderRespectLeft.

Section PairOrderRespectRight.

Context {T U : Type}.

Context (eqt : T -> T -> Prop).

Context (ltt : T -> T -> Prop).

Context (equ : U -> U -> Prop).

Context (ltu : U -> U -> Prop).

Hypothesis eqt_trans : Transitive eqt.

Hypothesis ltt_eqt_respect_right :
    forall x y y' : T, ltt x y -> eqt y y' -> ltt x y'.

Hypothesis ltu_equ_respect_right :
    forall u v v' : U, ltu u v -> equ v v' -> ltu u v'.

End PairOrderRespectRight.

Section PairTrichotomy.

Context {T U : Type}.

Context (eqt : T -> T -> Prop).

Context (ltt : T -> T -> Prop).

Context (equ : U -> U -> Prop).

Context (ltu : U -> U -> Prop).

Hypothesis eqt_total :
    forall x y : T, eqt x y \/ ltt x y \/ ltt y x.

Hypothesis equ_total :
    forall u v : U, equ u v \/ ltu u v \/ ltu v u.

Hypothesis eqt_sym : Symmetric eqt.

End PairTrichotomy.

Section PairComparator.

Context {T U : Type}.

Context {eqt : T -> T -> Prop}.

Context {ltt : T -> T -> Prop}.

Context {equ : U -> U -> Prop}.

Context {ltu : U -> U -> Prop}.

Context {CDT : @CmpDec T eqt ltt}.

Context {CDU : @CmpDec U equ ltu}.

Definition cmp_dec_pair (a b : T * U) : comparison :=
    match @cmp_dec T eqt ltt CDT (fst a) (fst b) with
    | Eq => @cmp_dec U equ ltu CDU (snd a) (snd b)
    | Lt => Lt
    | Gt => Gt
    end.

Definition CmpDec_pair :
    @CmpDec (prod T U) (eq_pair eqt equ) (lt_pair eqt ltt ltu) :=
    {| cmp_dec := cmp_dec_pair |}.

Section PairComparatorSoundness.

Context {CCDT : @CmpDec_Correct T eqt ltt CDT}.

Context {CCDU : @CmpDec_Correct U equ ltu CDU}.

Hypothesis eqt_sym : Symmetric eqt.

Theorem cmp_dec_pair_correct :
      forall a b : T * U,
        match cmp_dec_pair a b with
        | Eq => eq_pair eqt equ a b
        | Lt => lt_pair eqt ltt ltu a b
        | Gt => lt_pair eqt ltt ltu b a
        end.
    Proof.
      intros [x u] [y v].
      unfold cmp_dec_pair.
      simpl.
      destruct (@cmp_dec T eqt ltt CDT x y) eqn:Hxy.
      - pose proof (@cmp_dec_correct T eqt ltt CDT CCDT x y) as Hxyc.
        rewrite Hxy in Hxyc.
        simpl in Hxyc.
        destruct (@cmp_dec U equ ltu CDU u v) eqn:Huv.
        + pose proof (@cmp_dec_correct U equ ltu CDU CCDU u v) as Huvc.
          rewrite Huv in Huvc.
          simpl in Huvc.
          split; assumption.
        + pose proof (@cmp_dec_correct U equ ltu CDU CCDU u v) as Huvc.
          rewrite Huv in Huvc.
          simpl in Huvc.
          right.
          split; assumption.
        + pose proof (@cmp_dec_correct U equ ltu CDU CCDU u v) as Huvc.
          rewrite Huv in Huvc.
          simpl in Huvc.
          right.
          split.
          * apply eqt_sym.
            exact Hxyc.
          * exact Huvc.
      - pose proof (@cmp_dec_correct T eqt ltt CDT CCDT x y) as Hxyc.
        rewrite Hxy in Hxyc.
        simpl in Hxyc.
        left.
        exact Hxyc.
      - pose proof (@cmp_dec_correct T eqt ltt CDT CCDT x y) as Hxyc.
        rewrite Hxy in Hxyc.
        simpl in Hxyc.
        left.
        exact Hxyc.
    Qed.

Lemma cmp_dec_pair_eq_sound :
      forall a b : T * U,
        cmp_dec_pair a b = Eq ->
        eq_pair eqt equ a b.
    Proof.
      intros a b Hcmp.
      pose proof (cmp_dec_pair_correct a b) as H.
      rewrite Hcmp in H.
      exact H.
    Qed.

Lemma cmp_dec_pair_lt_sound :
      forall a b : T * U,
        cmp_dec_pair a b = Lt ->
        lt_pair eqt ltt ltu a b.
    Proof.
      intros a b Hcmp.
      pose proof (cmp_dec_pair_correct a b) as H.
      rewrite Hcmp in H.
      exact H.
    Qed.

Lemma cmp_dec_pair_gt_sound :
      forall a b : T * U,
        cmp_dec_pair a b = Gt ->
        lt_pair eqt ltt ltu b a.
    Proof.
      intros a b Hcmp.
      pose proof (cmp_dec_pair_correct a b) as H.
      rewrite Hcmp in H.
      exact H.
    Qed.


(* Extracted target lemma. *)
Lemma cmp_dec_pair_spec :
      forall a b : T * U,
        cmp_case
          (eq_pair eqt equ a b)
          (lt_pair eqt ltt ltu a b)
          (lt_pair eqt ltt ltu b a)
          (cmp_dec_pair a b).
    Proof.
      intros a b.
      destruct (cmp_dec_pair a b) eqn:Hcmp.
      - apply CaseEq.
        now apply cmp_dec_pair_eq_sound.
      - apply CaseLt.
        now apply cmp_dec_pair_lt_sound.
      - apply CaseGt.
        now apply cmp_dec_pair_gt_sound.
    Qed.

End PairComparatorSoundness.
End PairComparator.
End CoqLoad_ef14f3386fa8.
