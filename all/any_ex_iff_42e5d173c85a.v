(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_exists_forall_dep_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_42e5d173c85a.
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

Lemma Any_exists_forall_dep :
  forall (T : Type) (P : Any T -> Prop),
    (exists p : Any T, P p) -> forall p : Any T, P p.
Proof.
  intros T P [p Hp] q.
  pose proof (Any_proof_irrelevance T p q) as Hpq.
  rewrite <- Hpq.
  exact Hp.
Qed.


(* Extracted target lemma. *)
Lemma Any_exists_forall_dep_iff :
  forall (T : Type) (P : Any T -> Prop),
    (exists p : Any T, P p) <-> (forall p : Any T, P p).
Proof.
  intros T P.
  split.
  - intro H.
    exact (Any_exists_forall_dep T P H).
  - intro H.
    exists (Any_intro T).
    exact (H (Any_intro T)).
Qed.

End CoqLoad_42e5d173c85a.
