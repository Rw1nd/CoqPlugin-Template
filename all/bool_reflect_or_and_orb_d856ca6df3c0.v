(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_orb_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d856ca6df3c0.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_orb_intro :
  forall (P P' Q Q' : Prop) (b1 b2 : bool),
    reflect P P' b1 ->
    reflect Q Q' b2 ->
    reflect (P \/ Q) (P' /\ Q') (orb b1 b2).
Proof.
  intros P P' Q Q' b1 b2 H1 H2.
  destruct H1.
  - destruct H2.
    + simpl.
      apply reflect_true.
      left.
      assumption.
    + simpl.
      apply reflect_true.
      left.
      assumption.
  - destruct H2.
    + simpl.
      apply reflect_true.
      right.
      assumption.
    + simpl.
      apply reflect_false.
      split.
      * assumption.
      * assumption.
Qed.

End CoqLoad_d856ca6df3c0.
