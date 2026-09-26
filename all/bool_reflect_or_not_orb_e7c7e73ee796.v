(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_orb_compl_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e7c7e73ee796.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_orb_compl_intro :
  forall (P Q : Prop) (b1 b2 : bool),
    reflect P (~ P) b1 ->
    reflect Q (~ Q) b2 ->
    reflect (P \/ Q) (~ (P \/ Q)) (orb b1 b2).
Proof.
  intros P Q b1 b2 H1 H2.
  destruct H1 as [HP | HnP].
  - destruct H2 as [HQ | HnQ].
    + simpl.
      apply reflect_true.
      left.
      assumption.
    + simpl.
      apply reflect_true.
      left.
      assumption.
  - destruct H2 as [HQ | HnQ].
    + simpl.
      apply reflect_true.
      right.
      assumption.
    + simpl.
      apply reflect_false.
      intro HPQ.
      destruct HPQ as [HP | HQ].
      * apply HnP.
        exact HP.
      * apply HnQ.
        exact HQ.
Qed.

End CoqLoad_e7c7e73ee796.
