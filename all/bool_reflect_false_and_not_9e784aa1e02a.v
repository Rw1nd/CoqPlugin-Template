(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_exclusive_branches
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9e784aa1e02a.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_exclusive_branches :
  forall (P Q : Prop) (b : bool),
    reflect P Q b -> (P -> Q -> False) -> ~(P /\ Q).
Proof.
  intros P Q b H Hex [HP HQ].
  apply (Hex HP HQ).
Qed.

End CoqLoad_9e784aa1e02a.
