(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_from_implication
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f3d97fd9ec1f.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_from_implication (P Q : Prop) : (P -> Q) -> Injective P.
Proof.
  intro H.
  refine {| result := Q; injection := H |}.
Qed.

End CoqLoad_f3d97fd9ec1f.
