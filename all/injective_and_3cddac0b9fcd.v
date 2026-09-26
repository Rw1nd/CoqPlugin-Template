(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_from_and_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3cddac0b9fcd.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_from_and_left (P Q : Prop) (injP : Injective P) :
  Injective (P /\ Q).
Proof.
  refine {| result := injP.(result) |}.
  intro HPQ.
  exact (injP.(injection) (proj1 HPQ)).
Qed.

End CoqLoad_3cddac0b9fcd.
