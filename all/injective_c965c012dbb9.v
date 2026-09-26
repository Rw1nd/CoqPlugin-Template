(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_to_or_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c965c012dbb9.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_to_or_right (P Q : Prop) (injP : Injective P) : Injective P.
Proof.
  refine {| result := Q \/ injP.(result) |}.
  intro p.
  right.
  exact (injP.(injection) p).
Qed.

End CoqLoad_c965c012dbb9.
