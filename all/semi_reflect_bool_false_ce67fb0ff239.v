(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: semi_reflect_false_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ce67fb0ff239.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma semi_reflect_false_intro :
  forall (P : Prop), semi_reflect P false.
Proof.
  intro P.
  apply semi_reflect_false.
Qed.

End CoqLoad_ce67fb0ff239.
