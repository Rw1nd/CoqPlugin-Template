(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: negb_true_iff_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7f1ecdc30d2d.
Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Structures.Sets.


(* Extracted target lemma. *)
Lemma negb_true_iff_false :
  forall b : bool,
    negb b = true <-> b = false.
Proof.
  destruct b; simpl; split; intro H; intuition congruence.
Qed.

End CoqLoad_7f1ecdc30d2d.
