(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_exists_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c252c04c6db.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_exists_intro
  (A : Type) (P : Prop) (Q : A -> Prop) (t : A) :
  (P -> Q t) -> Injective P.
Proof.
  intro H.
  refine {| result := exists x : A, Q x |}.
  intro p.
  exists t.
  exact (H p).
Qed.

End CoqLoad_3c252c04c6db.
