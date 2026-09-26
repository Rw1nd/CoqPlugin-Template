(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_or_intror
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e3396d05dff8.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_or_intror (P Q : Prop) : Injective Q.
Proof.
  refine {| result := P \/ Q |}.
  intro q.
  right.
  exact q.
Qed.

End CoqLoad_e3396d05dff8.
