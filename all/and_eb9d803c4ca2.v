(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: uncurry_implication
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eb9d803c4ca2.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma uncurry_implication (P Q R : Prop) : (P -> Q -> R) -> P /\ Q -> R.
Proof.
  intros H HPQ.
  destruct HPQ as [p q].
  exact (H p q).
Qed.

End CoqLoad_eb9d803c4ca2.
