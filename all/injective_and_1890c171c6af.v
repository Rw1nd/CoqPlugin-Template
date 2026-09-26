(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_and_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1890c171c6af.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_and_right (P Q : Prop) : Injective (P /\ Q).
Proof.
  refine {| result := Q |}.
  intro HPQ.
  exact (proj2 HPQ).
Qed.

End CoqLoad_1890c171c6af.
