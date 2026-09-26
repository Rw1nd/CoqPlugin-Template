(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_and_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_49a302381763.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_and_left (P Q : Prop) : Injective (P /\ Q).
Proof.
  refine {| result := P |}.
  intro HPQ.
  exact (proj1 HPQ).
Qed.

End CoqLoad_49a302381763.
