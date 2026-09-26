(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_false_complete_under_exclusive
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2e0767eff272.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_false_complete_under_exclusive :
  forall (P Q : Prop) (b : bool),
    reflect P Q b -> (Q -> P -> False) -> Q -> b = false.
Proof.
  intros P Q b H Hex HQ.
  destruct H as [HP | HQ'].
  - exfalso.
    apply (Hex HQ HP).
  - reflexivity.
Qed.

End CoqLoad_2e0767eff272.
