(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: ex_falso
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f70d899a4883.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma ex_falso (P : Prop) : False -> P.
Proof.
  intro H.
  destruct H.
Qed.

End CoqLoad_f70d899a4883.
