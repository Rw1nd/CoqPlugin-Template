(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: not_as_implication
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_60d9f04b27fa.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma not_as_implication (P : Prop) : ~ P -> P -> False.
Proof.
  intros H p.
  exact (H p).
Qed.

End CoqLoad_60d9f04b27fa.
