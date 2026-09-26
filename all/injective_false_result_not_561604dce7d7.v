(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_result_false_implies_not
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_561604dce7d7.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_result_false_implies_not (P : Prop) (injP : Injective P) :
  (injP.(result) -> False) -> ~ P.
Proof.
  intros H p.
  exact (H (injP.(injection) p)).
Qed.

End CoqLoad_561604dce7d7.
