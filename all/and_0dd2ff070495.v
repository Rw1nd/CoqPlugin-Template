(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: curry_implication
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0dd2ff070495.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma curry_implication (P Q R : Prop) : (P /\ Q -> R) -> P -> Q -> R.
Proof.
  intros H p q.
  exact (H (conj p q)).
Qed.

End CoqLoad_0dd2ff070495.
