(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_from_and_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8dd5d89060d1.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_from_and_right (P Q : Prop) (injQ : Injective Q) :
  Injective (P /\ Q).
Proof.
  refine {| result := injQ.(result) |}.
  intro HPQ.
  exact (injQ.(injection) (proj2 HPQ)).
Qed.

End CoqLoad_8dd5d89060d1.
