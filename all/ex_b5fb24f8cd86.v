(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: exists_imp_map
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b5fb24f8cd86.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma exists_imp_map
  (A : Type) (F G : A -> Prop) :
  (forall x : A, F x -> G x) -> (exists x : A, F x) -> exists x : A, G x.
Proof.
  intros H Hex.
  destruct Hex as [x Hx].
  exists x.
  exact (H x Hx).
Qed.

End CoqLoad_b5fb24f8cd86.
