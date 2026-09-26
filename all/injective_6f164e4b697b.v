(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_to_or_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6f164e4b697b.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_to_or_left (P Q : Prop) (injP : Injective P) : Injective P.
Proof.
  refine {| result := injP.(result) \/ Q |}.
  intro p.
  left.
  exact (injP.(injection) p).
Qed.

End CoqLoad_6f164e4b697b.
