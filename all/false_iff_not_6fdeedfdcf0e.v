(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: not_iff_implication_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6fdeedfdcf0e.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma not_iff_implication_false (P : Prop) : (~ P) <-> (P -> False).
Proof.
  split; intro H; exact H.
Qed.

End CoqLoad_6fdeedfdcf0e.
