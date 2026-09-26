(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_65_theories_Data_PPair.v
   Target lemma: ppair_eqb_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1016e315e94c.
Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Data.PPair.

Require Import Coq.Bool.Bool.

Set Implicit Arguments.

Definition ppair_eqb
  {T U : Type}
  {T_eq_dec : RelDec (@eq T)}
  {U_eq_dec : RelDec (@eq U)}
  (p1 p2 : pprod T U) : bool :=
  pfst p1 ?[ eq ] pfst p2 && psnd p1 ?[ eq ] psnd p2.

Section PPairEqbFacts.

Context {T U : Type}.

Context {T_eq_dec : RelDec (@eq T)}.

Context {U_eq_dec : RelDec (@eq U)}.

Hypothesis T_eqb_eq : forall x y : T, (x ?[ eq ] y) = true <-> x = y.

Hypothesis U_eqb_eq : forall x y : U, (x ?[ eq ] y) = true <-> x = y.

Lemma T_eqb_refl
    : forall x : T, (x ?[ eq ] x) = true.
  Proof.
    intro x.
    apply (proj2 (T_eqb_eq x x)).
    reflexivity.
  Qed.

Lemma U_eqb_refl
    : forall y : U, (y ?[ eq ] y) = true.
  Proof.
    intro y.
    apply (proj2 (U_eqb_eq y y)).
    reflexivity.
  Qed.

Lemma ppair_eqb_refl
    : forall p : pprod T U, ppair_eqb p p = true.
  Proof.
    intros [x y].
    unfold ppair_eqb.
    rewrite T_eqb_refl.
    rewrite U_eqb_refl.
    reflexivity.
  Qed.

Lemma ppair_eqb_sound
    : forall p1 p2 : pprod T U,
      ppair_eqb p1 p2 = true ->
      p1 = p2.
  Proof.
    intros [x1 y1] [x2 y2] H.
    unfold ppair_eqb in H.
    apply andb_true_iff in H as [Hx Hy].
    apply (proj1 (T_eqb_eq x1 x2)) in Hx.
    apply (proj1 (U_eqb_eq y1 y2)) in Hy.
    subst.
    reflexivity.
  Qed.

Lemma ppair_eqb_complete
    : forall p1 p2 : pprod T U,
      p1 = p2 ->
      ppair_eqb p1 p2 = true.
  Proof.
    intros p1 p2 H.
    subst.
    apply ppair_eqb_refl.
  Qed.


(* Extracted target lemma. *)
Lemma ppair_eqb_sym
    : forall p1 p2 : pprod T U,
      ppair_eqb p1 p2 = ppair_eqb p2 p1.
  Proof.
    intros p1 p2.
    destruct (ppair_eqb p1 p2) eqn:H12.
    - apply ppair_eqb_sound in H12.
      subst.
      rewrite ppair_eqb_refl.
      reflexivity.
    - destruct (ppair_eqb p2 p1) eqn:H21.
      + exfalso.
        assert (Htrue : ppair_eqb p1 p2 = true).
        { apply ppair_eqb_complete.
          symmetry.
          apply ppair_eqb_sound.
          exact H21. }
        rewrite Htrue in H12.
        discriminate.
      + reflexivity.
  Qed.

End PPairEqbFacts.
End CoqLoad_1016e315e94c.
