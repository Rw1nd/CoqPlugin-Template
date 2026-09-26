(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_exists_forall_dep
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1da2c8666c7b.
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


(* Extracted target lemma. *)
Lemma Any_exists_forall_dep :
  forall (T : Type) (P : Any T -> Prop),
    (exists p : Any T, P p) -> forall p : Any T, P p.
Proof.
  intros T P [p Hp] q.
  pose proof (Any_proof_irrelevance T p q) as Hpq.
  rewrite <- Hpq.
  exact Hp.
Qed.

End CoqLoad_1da2c8666c7b.
