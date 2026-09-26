(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_true_complete_under_exclusive
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9483e1a937d3.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_true_complete_under_exclusive :
  forall (P Q : Prop) (b : bool),
    reflect P Q b -> (P -> Q -> False) -> P -> b = true.
Proof.
  intros P Q b H Hex HP.
  destruct H as [HP' | HQ].
  - reflexivity.
  - exfalso.
    apply (Hex HP HQ).
Qed.

End CoqLoad_9483e1a937d3.
