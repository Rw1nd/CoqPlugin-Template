(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_andb_compl_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_34d3648b088c.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_andb_compl_intro :
  forall (P Q : Prop) (b1 b2 : bool),
    reflect P (~ P) b1 ->
    reflect Q (~ Q) b2 ->
    reflect (P /\ Q) (~ (P /\ Q)) (andb b1 b2).
Proof.
  intros P Q b1 b2 H1 H2.
  destruct H1 as [HP | HnP].
  - destruct H2 as [HQ | HnQ].
    + simpl.
      apply reflect_true.
      split.
      * assumption.
      * assumption.
    + simpl.
      apply reflect_false.
      intro HPQ.
      apply HnQ.
      exact (proj2 HPQ).
  - destruct H2 as [HQ | HnQ].
    + simpl.
      apply reflect_false.
      intro HPQ.
      apply HnP.
      exact (proj1 HPQ).
    + simpl.
      apply reflect_false.
      intro HPQ.
      apply HnP.
      exact (proj1 HPQ).
Qed.

End CoqLoad_34d3648b088c.
