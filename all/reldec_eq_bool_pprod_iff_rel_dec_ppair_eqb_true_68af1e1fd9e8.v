(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_65_theories_Data_PPair.v
   Target lemma: ppair_eqb_sound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_68af1e1fd9e8.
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

End PPairEqbFacts.
End CoqLoad_68af1e1fd9e8.
