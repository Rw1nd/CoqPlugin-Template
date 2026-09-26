(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_compl_decidable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b480f1517ecb.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_compl_decidable :
  forall (P : Prop) (b : bool),
    reflect P (~ P) b -> P \/ ~ P.
Proof.
  intros P b H.
  destruct H.
  - left.
    assumption.
  - right.
    assumption.
Qed.

End CoqLoad_b480f1517ecb.
