(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_65_theories_Data_PPair.v
   Target lemma: U_eqb_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_969cc593ece6.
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


(* Extracted target lemma. *)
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

End PPairEqbFacts.
End CoqLoad_969cc593ece6.
