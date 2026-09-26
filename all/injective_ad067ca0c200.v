(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_weaken_premise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ad067ca0c200.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_weaken_premise (P P' : Prop) (injP : Injective P) :
  (P' -> P) -> Injective P'.
Proof.
  intro H.
  refine {| result := injP.(result) |}.
  intro p'.
  exact (injP.(injection) (H p')).
Qed.

End CoqLoad_ad067ca0c200.
