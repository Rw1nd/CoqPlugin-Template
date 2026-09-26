(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: orb_true_iff'
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7f4b95a3fc20.
Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Structures.Sets.


(* Extracted target lemma. *)
Lemma orb_true_iff' :
  forall b1 b2 : bool,
    orb b1 b2 = true <-> b1 = true \/ b2 = true.
Proof.
  destruct b1, b2; simpl; split; intro H; intuition congruence.
Qed.

End CoqLoad_7f4b95a3fc20.
