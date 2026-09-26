(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: semi_reflect_sound_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d3973b1890d5.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma semi_reflect_sound_true :
  forall (P : Prop) (b : bool),
    semi_reflect P b -> b = true -> P.
Proof.
  intros P b H Hb.
  destruct H.
  - assumption.
  - discriminate Hb.
Qed.

End CoqLoad_d3973b1890d5.
