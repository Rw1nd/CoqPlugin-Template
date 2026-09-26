(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_identity
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e9d21f366c6c.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_identity (P : Prop) : Injective P.
Proof.
  refine {| result := P |}.
  intro p.
  exact p.
Qed.

End CoqLoad_e9d21f366c6c.
