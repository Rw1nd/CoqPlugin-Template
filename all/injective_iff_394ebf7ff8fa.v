(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_respect_iff_premise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_394ebf7ff8fa.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_respect_iff_premise (P P' : Prop) (injP : Injective P) :
  (P' <-> P) -> Injective P'.
Proof.
  intro H.
  refine {| result := injP.(result) |}.
  intro p'.
  exact (injP.(injection) (proj1 H p')).
Qed.

End CoqLoad_394ebf7ff8fa.
