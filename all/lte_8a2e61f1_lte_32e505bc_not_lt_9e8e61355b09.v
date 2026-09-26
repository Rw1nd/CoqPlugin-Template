(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: lt_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9e8e61355b09.
Require Import Coq.Bool.Bool.

Require Import Equivalence.

Require Import ExtLib.Core.RelDec.

Require Import Coq.Classes.RelationClasses.

Require Import ExtLib.Programming.Le.

Definition lte_equiv {T : Type} {L : Lte T} (x y : T) : Prop :=
  lte x y /\ lte y x.

Section Basic_Order_Facts.

Context {T : Type} {L : Lte T}.


(* Extracted target lemma. *)
Lemma lt_intro :
    forall x y : T, lte x y -> ~ lte y x -> lt x y.
  Proof.
    intros x y Hxy Hyx.
    split; assumption.
  Qed.

End Basic_Order_Facts.
End CoqLoad_9e8e61355b09.
