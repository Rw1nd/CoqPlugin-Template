(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_branch_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ad22933988f1.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_branch_cases :
  forall (P Q : Prop) (b : bool),
    reflect P Q b -> (b = true /\ P) \/ (b = false /\ Q).
Proof.
  intros P Q b H.
  destruct H.
  - left.
    split.
    + reflexivity.
    + assumption.
  - right.
    split.
    + reflexivity.
    + assumption.
Qed.

End CoqLoad_ad22933988f1.
