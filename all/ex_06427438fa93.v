(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: exists_imp_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_06427438fa93.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma exists_imp_elim
  (A : Type) (F : A -> Prop) (R : Prop) :
  (forall x : A, F x -> R) -> (exists x : A, F x) -> R.
Proof.
  intros H Hex.
  destruct Hex as [x Hx].
  exact (H x Hx).
Qed.

End CoqLoad_06427438fa93.
