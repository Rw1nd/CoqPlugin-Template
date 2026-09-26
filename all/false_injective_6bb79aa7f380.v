(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_to_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6bb79aa7f380.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_to_false (P : Prop) : (P -> False) -> Injective P.
Proof.
  intro H.
  refine {| result := False; injection := H |}.
Qed.

End CoqLoad_6bb79aa7f380.
