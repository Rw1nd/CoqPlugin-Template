(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_singleton
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_83980beabf85.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.

Lemma Any_intro : forall T : Type, Any T.
Proof.
  intro T.
  constructor.
Qed.

Lemma Any_proof_irrelevance :
  forall (T : Type) (p q : Any T), p = q.
Proof.
  intros T p q.
  destruct p.
  destruct q.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma Any_singleton :
  forall (T : Type) (p : Any T), p = Any_intro T.
Proof.
  intros T p.
  exact (Any_proof_irrelevance T p (Any_intro T)).
Qed.

End CoqLoad_83980beabf85.
