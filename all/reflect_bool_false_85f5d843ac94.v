(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_false_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_85f5d843ac94.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_false_elim :
  forall (P Q : Prop), reflect P Q false -> Q.
Proof.
  intros P Q H.
  apply (reflect_false_inv P Q).
  exact H.
Qed.

End CoqLoad_85f5d843ac94.
