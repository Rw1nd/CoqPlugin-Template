(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_65_theories_Data_PPair.v
   Target lemma: ppair_eqb_false_fst_or_snd
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ce43e2b93d4f.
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

Lemma T_eqb_false_iff
    : forall x y : T, (x ?[ eq ] y) = false <-> x <> y.
  Proof.
    intros x y.
    split.
    - intros Hfalse Heq.
      pose proof (proj2 (T_eqb_eq x y) Heq) as Htrue.
      rewrite Htrue in Hfalse.
      discriminate.
    - intro Hneq.
      destruct (x ?[ eq ] y) eqn:Hxy.
      + exfalso.
        apply Hneq.
        apply (proj1 (T_eqb_eq x y)).
        exact Hxy.
      + reflexivity.
  Qed.

Lemma U_eqb_false_iff
    : forall x y : U, (x ?[ eq ] y) = false <-> x <> y.
  Proof.
    intros x y.
    split.
    - intros Hfalse Heq.
      pose proof (proj2 (U_eqb_eq x y) Heq) as Htrue.
      rewrite Htrue in Hfalse.
      discriminate.
    - intro Hneq.
      destruct (x ?[ eq ] y) eqn:Hxy.
      + exfalso.
        apply Hneq.
        apply (proj1 (U_eqb_eq x y)).
        exact Hxy.
      + reflexivity.
  Qed.

Lemma ppair_eqb_false_iff
    : forall p1 p2 : pprod T U,
      ppair_eqb p1 p2 = false <->
      pfst p1 <> pfst p2 \/ psnd p1 <> psnd p2.
  Proof.
    intros [x1 y1] [x2 y2].
    split.
    - intro H.
      unfold ppair_eqb in H.
      apply andb_false_iff in H.
      destruct H as [Hx | Hy].
      + left.
        apply (proj1 (T_eqb_false_iff x1 x2)).
        exact Hx.
      + right.
        apply (proj1 (U_eqb_false_iff y1 y2)).
        exact Hy.
    - intros [Hf | Hs].
      + unfold ppair_eqb.
        simpl.
        assert (Hx : (x1 ?[ eq ] x2) = false).
        { apply (proj2 (T_eqb_false_iff x1 x2)). exact Hf. }
        rewrite Hx.
        reflexivity.
      + unfold ppair_eqb.
        simpl.
        assert (Hy : (y1 ?[ eq ] y2) = false).
        { apply (proj2 (U_eqb_false_iff y1 y2)). exact Hs. }
        destruct (x1 ?[ eq ] x2); simpl; try rewrite Hy; reflexivity.
  Qed.


(* Extracted target lemma. *)
Lemma ppair_eqb_false_fst_or_snd
    : forall p1 p2 : pprod T U,
      ppair_eqb p1 p2 = false ->
      pfst p1 <> pfst p2 \/ psnd p1 <> psnd p2.
  Proof.
    intros p1 p2 H.
    apply (proj1 (ppair_eqb_false_iff p1 p2)).
    exact H.
  Qed.

End PPairEqbFacts.
End CoqLoad_ce43e2b93d4f.
