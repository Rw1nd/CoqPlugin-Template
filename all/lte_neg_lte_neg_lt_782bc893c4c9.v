(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: neg_lte_implies_neg_lt
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_782bc893c4c9.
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


(* Extracted target lemma. *)
Lemma neg_lte_implies_neg_lt :
    forall x y : T, neg_lte x y -> neg_lt x y.
  Proof.
    intros x y Hnlte Hlt.
    apply Hnlte.
    exact (lt_elim_l x y Hlt).
  Qed.

End Basic_Order_Facts.
End CoqLoad_782bc893c4c9.
