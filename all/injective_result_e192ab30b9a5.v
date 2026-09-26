(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_sound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e192ab30b9a5.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_sound (P : Prop) (injP : Injective P) : P -> injP.(result).
Proof.
  intro p.
  exact (injP.(injection) p).
Qed.

End CoqLoad_e192ab30b9a5.
