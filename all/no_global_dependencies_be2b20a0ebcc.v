(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: implication_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_be2b20a0ebcc.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma implication_refl (P : Prop) : P -> P.
Proof.
  intro p.
  exact p.
Qed.

End CoqLoad_be2b20a0ebcc.
