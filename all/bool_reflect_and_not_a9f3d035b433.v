(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_compl_exclusive
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a9f3d035b433.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_compl_exclusive :
  forall (P : Prop) (b : bool),
    reflect P (~ P) b -> ~(P /\ ~ P).
Proof.
  intros P b H [HP HnP].
  apply HnP.
  exact HP.
Qed.

End CoqLoad_a9f3d035b433.
