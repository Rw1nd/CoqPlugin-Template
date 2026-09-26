(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: lt_implies_neg_lte_rev
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f355002593be.
Require Import Coq.Bool.Bool.

Require Import Equivalence.

Require Import ExtLib.Core.RelDec.

Require Import Coq.Classes.RelationClasses.

Require Import ExtLib.Programming.Le.

Definition lte_equiv {T : Type} {L : Lte T} (x y : T) : Prop :=
  lte x y /\ lte y x.

Section Basic_Order_Facts.

Context {T : Type} {L : Lte T}.

Lemma lt_elim_r :
    forall x y : T, lt x y -> ~ lte y x.
  Proof.
    intros x y Hlt.
    destruct Hlt as [_ Hyx].
    exact Hyx.
  Qed.


(* Extracted target lemma. *)
Lemma lt_implies_neg_lte_rev :
    forall x y : T, lt x y -> neg_lte y x.
  Proof.
    intros x y Hlt.
    exact (lt_elim_r x y Hlt).
  Qed.

End Basic_Order_Facts.
End CoqLoad_f355002593be.
