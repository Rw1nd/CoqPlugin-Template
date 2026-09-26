(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: semi_reflect_orb_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_04b4bdf78ac7.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma semi_reflect_orb_intro :
  forall (P Q : Prop) (b1 b2 : bool),
    semi_reflect P b1 ->
    semi_reflect Q b2 ->
    semi_reflect (P \/ Q) (orb b1 b2).
Proof.
  intros P Q b1 b2 H1 H2.
  destruct H1.
  - destruct H2.
    + simpl.
      apply semi_reflect_true.
      left.
      assumption.
    + simpl.
      apply semi_reflect_true.
      left.
      assumption.
  - destruct H2.
    + simpl.
      apply semi_reflect_true.
      right.
      assumption.
    + simpl.
      apply semi_reflect_false.
Qed.

End CoqLoad_04b4bdf78ac7.
