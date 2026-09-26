(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_proof_irrelevance
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d917445d0ce6.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_proof_irrelevance :
  forall (T : Type) (p q : Any T), p = q.
Proof.
  intros T p q.
  destruct p.
  destruct q.
  reflexivity.
Qed.

End CoqLoad_d917445d0ce6.
