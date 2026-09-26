(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_exists_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f7d6e796c07e.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_exists_elim
  (A : Type) (F : A -> Prop) (R : Prop) :
  (forall x : A, F x -> R) -> Injective (exists x : A, F x).
Proof.
  intro H.
  refine {| result := R |}.
  intro Hex.
  destruct Hex as [x Hx].
  exact (H x Hx).
Qed.

End CoqLoad_f7d6e796c07e.
