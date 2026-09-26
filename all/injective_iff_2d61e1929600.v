(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_of_iff_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2d61e1929600.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_of_iff_left (P Q : Prop) : (P <-> Q) -> Injective P.
Proof.
  intro H.
  refine {| result := Q |}.
  intro p.
  exact (proj1 H p).
Qed.

End CoqLoad_2d61e1929600.
