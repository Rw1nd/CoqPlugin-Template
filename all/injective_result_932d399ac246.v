(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_map_result
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_932d399ac246.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_map_result (P R : Prop) (injP : Injective P) :
  (injP.(result) -> R) -> Injective P.
Proof.
  intro H.
  refine {| result := R |}.
  intro p.
  exact (H (injP.(injection) p)).
Qed.

End CoqLoad_932d399ac246.
