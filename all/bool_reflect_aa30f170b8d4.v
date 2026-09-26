(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_case_analysis
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_aa30f170b8d4.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_case_analysis :
  forall (P Q : Prop) (b : bool) (R : Type),
    reflect P Q b -> (P -> R) -> (Q -> R) -> R.
Proof.
  intros P Q b R H HP HQ.
  destruct H.
  - apply HP.
    assumption.
  - apply HQ.
    assumption.
Qed.

End CoqLoad_aa30f170b8d4.
