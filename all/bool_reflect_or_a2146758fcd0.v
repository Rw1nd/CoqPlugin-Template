(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_decidable_or
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a2146758fcd0.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_decidable_or :
  forall (P Q : Prop) (b : bool),
    reflect P Q b -> P \/ Q.
Proof.
  intros P Q b H.
  destruct H.
  - left.
    assumption.
  - right.
    assumption.
Qed.

End CoqLoad_a2146758fcd0.
