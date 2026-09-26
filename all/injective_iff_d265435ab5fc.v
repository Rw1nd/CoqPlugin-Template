(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_of_iff_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d265435ab5fc.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_of_iff_right (P Q : Prop) : (P <-> Q) -> Injective Q.
Proof.
  intro H.
  refine {| result := P |}.
  intro q.
  exact (proj2 H q).
Qed.

End CoqLoad_d265435ab5fc.
