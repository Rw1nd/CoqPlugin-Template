(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: neg_lt_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1b9b760aec26.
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
Lemma neg_lt_iff :
    forall x y : T, neg_lt x y <-> ~ lt x y.
  Proof.
    intros x y.
    unfold neg_lt.
    split; intro H; exact H.
  Qed.

End Basic_Order_Facts.
End CoqLoad_1b9b760aec26.
