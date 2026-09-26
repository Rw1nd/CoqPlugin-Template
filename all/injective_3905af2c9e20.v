(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_or_introl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3905af2c9e20.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_or_introl (P Q : Prop) : Injective P.
Proof.
  refine {| result := P \/ Q |}.
  intro p.
  left.
  exact p.
Qed.

End CoqLoad_3905af2c9e20.
