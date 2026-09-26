(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_dep_exists_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d0474bbc2bea.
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
Lemma Any_dep_exists_iff :
  forall (T : Type) (P : Any T -> Prop) (p0 : Any T),
    (exists p : Any T, P p) <-> P p0.
Proof.
  intros T P p0.
  split.
  - intro H.
    exact ((Any_exists_forall_dep T P H) p0).
  - intro Hp0.
    exists p0.
    exact Hp0.
Qed.

End CoqLoad_d0474bbc2bea.
