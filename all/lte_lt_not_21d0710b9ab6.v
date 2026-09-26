(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: lt_asym_basic
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_21d0710b9ab6.
Require Import Coq.Bool.Bool.

Require Import Equivalence.

Require Import ExtLib.Core.RelDec.

Require Import Coq.Classes.RelationClasses.

Require Import ExtLib.Programming.Le.

Definition lte_equiv {T : Type} {L : Lte T} (x y : T) : Prop :=
  lte x y /\ lte y x.

Section Basic_Order_Facts.

Context {T : Type} {L : Lte T}.

Lemma lt_elim_l :
    forall x y : T, lt x y -> lte x y.
  Proof.
    intros x y Hlt.
    destruct Hlt as [Hxy _].
    exact Hxy.
  Qed.

Lemma lt_elim_r :
    forall x y : T, lt x y -> ~ lte y x.
  Proof.
    intros x y Hlt.
    destruct Hlt as [_ Hyx].
    exact Hyx.
  Qed.


(* Extracted target lemma. *)
Lemma lt_asym_basic :
    forall x y : T, lt x y -> ~ lt y x.
  Proof.
    intros x y Hxy Hyx.
    apply (lt_elim_r x y Hxy).
    exact (lt_elim_l y x Hyx).
  Qed.

End Basic_Order_Facts.
End CoqLoad_21d0710b9ab6.
