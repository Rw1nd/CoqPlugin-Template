(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: forall_imp_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_88430de47684.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma forall_imp_elim
  (A : Type) (P : Prop) (Q : A -> Prop) (t : A) :
  (P -> forall x : A, Q x) -> P -> Q t.
Proof.
  intros H p.
  exact ((H p) t).
Qed.

End CoqLoad_88430de47684.
