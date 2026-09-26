(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: semi_reflect_upgrade
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_abb555965ce9.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma semi_reflect_upgrade :
  forall (P Q : Prop) (b : bool),
    semi_reflect P b -> (b = false -> Q) -> reflect P Q b.
Proof.
  intros P Q b H Hf.
  destruct H.
  - apply reflect_true.
    assumption.
  - apply reflect_false.
    apply Hf.
    reflexivity.
Qed.

End CoqLoad_abb555965ce9.
