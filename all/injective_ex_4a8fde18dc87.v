(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_exists_map
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4a8fde18dc87.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_exists_map
  (A : Type) (F G : A -> Prop) :
  (forall x : A, F x -> G x) -> Injective (exists x : A, F x).
Proof.
  intro H.
  refine {| result := exists x : A, G x |}.
  intro Hex.
  destruct Hex as [x Hx].
  exists x.
  exact (H x Hx).
Qed.

End CoqLoad_4a8fde18dc87.
