(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: curry_uncurry_equiv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e9a2308d6183.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.

Lemma curry_implication (P Q R : Prop) : (P /\ Q -> R) -> P -> Q -> R.
Proof.
  intros H p q.
  exact (H (conj p q)).
Qed.

Lemma uncurry_implication (P Q R : Prop) : (P -> Q -> R) -> P /\ Q -> R.
Proof.
  intros H HPQ.
  destruct HPQ as [p q].
  exact (H p q).
Qed.


(* Extracted target lemma. *)
Lemma curry_uncurry_equiv (P Q R : Prop) : (P /\ Q -> R) <-> (P -> Q -> R).
Proof.
  split.
  - apply curry_implication.
  - apply uncurry_implication.
Qed.

End CoqLoad_e9a2308d6183.
