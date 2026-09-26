(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: semi_reflect_of_reflect
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e57572348504.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma semi_reflect_of_reflect :
  forall (P Q : Prop) (b : bool),
    reflect P Q b -> semi_reflect P b.
Proof.
  intros P Q b H.
  destruct H.
  - apply semi_reflect_true.
    assumption.
  - apply semi_reflect_false.
Qed.

End CoqLoad_e57572348504.
