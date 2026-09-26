(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_respect_iff_result
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_346a1a8e8673.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_respect_iff_result (P R : Prop) (injP : Injective P) :
  (injP.(result) <-> R) -> Injective P.
Proof.
  intro H.
  refine {| result := R |}.
  intro p.
  exact (proj1 H (injP.(injection) p)).
Qed.

End CoqLoad_346a1a8e8673.
