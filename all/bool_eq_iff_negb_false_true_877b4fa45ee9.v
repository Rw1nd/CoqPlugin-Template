(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_59_theories_Structures_Sets.v
   Target lemma: negb_false_iff_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_877b4fa45ee9.
Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Structures.Sets.


(* Extracted target lemma. *)
Lemma negb_false_iff_true :
  forall b : bool,
    negb b = false <-> b = true.
Proof.
  destruct b; simpl; split; intro H; intuition congruence.
Qed.

End CoqLoad_877b4fa45ee9.
