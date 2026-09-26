(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: semi_reflect_case_analysis
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c7943b016654.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma semi_reflect_case_analysis :
  forall (P : Prop) (b : bool) (R : Type),
    semi_reflect P b -> (P -> R) -> (b = false -> R) -> R.
Proof.
  intros P b R H HP Hf.
  destruct H.
  - apply HP.
    assumption.
  - apply Hf.
    reflexivity.
Qed.

End CoqLoad_c7943b016654.
