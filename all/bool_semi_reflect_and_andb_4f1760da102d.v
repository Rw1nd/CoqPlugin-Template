(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: semi_reflect_andb_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4f1760da102d.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma semi_reflect_andb_intro :
  forall (P Q : Prop) (b1 b2 : bool),
    semi_reflect P b1 ->
    semi_reflect Q b2 ->
    semi_reflect (P /\ Q) (andb b1 b2).
Proof.
  intros P Q b1 b2 H1 H2.
  destruct H1.
  - destruct H2.
    + simpl.
      apply semi_reflect_true.
      split.
      * assumption.
      * assumption.
    + simpl.
      apply semi_reflect_false.
  - destruct H2.
    + simpl.
      apply semi_reflect_false.
    + simpl.
      apply semi_reflect_false.
Qed.

End CoqLoad_4f1760da102d.
