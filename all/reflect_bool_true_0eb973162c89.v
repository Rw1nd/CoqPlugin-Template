(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_true_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0eb973162c89.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_true_elim :
  forall (P Q : Prop), reflect P Q true -> P.
Proof.
  intros P Q H.
  apply (reflect_true_inv P Q).
  exact H.
Qed.

End CoqLoad_0eb973162c89.
