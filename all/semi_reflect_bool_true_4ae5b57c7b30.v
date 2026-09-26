(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: semi_reflect_true_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4ae5b57c7b30.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma semi_reflect_true_elim :
  forall (P : Prop), semi_reflect P true -> P.
Proof.
  intros P H.
  apply (semi_reflect_true_inv P).
  exact H.
Qed.

End CoqLoad_4ae5b57c7b30.
