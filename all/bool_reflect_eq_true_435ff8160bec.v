(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_true_sound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_435ff8160bec.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_true_sound :
  forall (P Q : Prop) (b : bool),
    reflect P Q b -> b = true -> P.
Proof.
  intros P Q b H Hb.
  destruct H.
  - assumption.
  - discriminate Hb.
Qed.

End CoqLoad_435ff8160bec.
