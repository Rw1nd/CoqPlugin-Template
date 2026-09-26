(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: semi_reflect_branch_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8859f49f5c4a.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma semi_reflect_branch_cases :
  forall (P : Prop) (b : bool),
    semi_reflect P b -> (b = true /\ P) \/ b = false.
Proof.
  intros P b H.
  destruct H.
  - left.
    split.
    + reflexivity.
    + assumption.
  - right.
    reflexivity.
Qed.

End CoqLoad_8859f49f5c4a.
