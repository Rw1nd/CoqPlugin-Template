(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_dep_forall_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c83c22827008.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.

Lemma Any_proof_irrelevance :
  forall (T : Type) (p q : Any T), p = q.
Proof.
  intros T p q.
  destruct p.
  destruct q.
  reflexivity.
Qed.

Lemma Any_dep_intro_elim :
  forall (T : Type) (P : Any T -> Prop) (p0 : Any T),
    P p0 -> forall p : Any T, P p.
Proof.
  intros T P p0 Hp0 p.
  pose proof (Any_proof_irrelevance T p0 p) as Hpq.
  rewrite <- Hpq.
  exact Hp0.
Qed.


(* Extracted target lemma. *)
Lemma Any_dep_forall_iff :
  forall (T : Type) (P : Any T -> Prop) (p0 : Any T),
    (forall p : Any T, P p) <-> P p0.
Proof.
  intros T P p0.
  split.
  - intro H.
    apply H.
  - intro Hp0.
    exact (Any_dep_intro_elim T P p0 Hp0).
Qed.

End CoqLoad_c83c22827008.
