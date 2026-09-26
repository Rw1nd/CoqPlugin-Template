(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: semi_reflect_true_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ff49aabd2769.
Require Import ExtLib.Tactics.Consider.

Lemma semi_reflect_true_elim :
  forall (P : Prop), semi_reflect P true -> P.
Proof.
  intros P H.
  apply (semi_reflect_true_inv P).
  exact H.
Qed.


(* Extracted target lemma. *)
Lemma semi_reflect_true_iff :
  forall (P : Prop), semi_reflect P true -> P.
Proof.
  intros P H.
  apply semi_reflect_true_elim with (P := P).
  exact H.
Qed.

End CoqLoad_ff49aabd2769.
