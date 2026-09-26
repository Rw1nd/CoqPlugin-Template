(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: neg_lte_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_43452e3b14fe.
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
Lemma neg_lte_iff :
    forall x y : T, neg_lte x y <-> ~ lte x y.
  Proof.
    intros x y.
    unfold neg_lte.
    split; intro H; exact H.
  Qed.

End Basic_Order_Facts.
End CoqLoad_43452e3b14fe.
