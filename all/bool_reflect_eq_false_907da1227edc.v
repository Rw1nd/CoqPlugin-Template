(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_false_sound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_907da1227edc.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_false_sound :
  forall (P Q : Prop) (b : bool),
    reflect P Q b -> b = false -> Q.
Proof.
  intros P Q b H Hb.
  destruct H.
  - discriminate Hb.
  - assumption.
Qed.

End CoqLoad_907da1227edc.
