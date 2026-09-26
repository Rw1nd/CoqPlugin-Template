(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_andb_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9afc567719a2.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_andb_intro :
  forall (P P' Q Q' : Prop) (b1 b2 : bool),
    reflect P P' b1 ->
    reflect Q Q' b2 ->
    reflect (P /\ Q) (P' \/ Q') (andb b1 b2).
Proof.
  intros P P' Q Q' b1 b2 H1 H2.
  destruct H1.
  - destruct H2.
    + simpl.
      apply reflect_true.
      split.
      * assumption.
      * assumption.
    + simpl.
      apply reflect_false.
      right.
      assumption.
  - destruct H2.
    + simpl.
      apply reflect_false.
      left.
      assumption.
    + simpl.
      apply reflect_false.
      left.
      assumption.
Qed.

End CoqLoad_9afc567719a2.
