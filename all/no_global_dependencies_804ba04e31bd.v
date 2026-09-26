(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: forall_imp_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_804ba04e31bd.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma forall_imp_intro
  (A : Type) (P : Prop) (Q : A -> Prop) :
  (forall x : A, P -> Q x) -> P -> forall x : A, Q x.
Proof.
  intros H p x.
  exact (H x p).
Qed.

End CoqLoad_804ba04e31bd.
