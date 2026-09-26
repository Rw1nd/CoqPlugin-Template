(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_exists_from_instance
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2eefc5d24077.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_exists_from_instance
  (A : Type) (P : Prop) (Q : A -> Prop) (injP : Injective P) (t : A) :
  (injP.(result) -> Q t) -> Injective P.
Proof.
  intro H.
  refine {| result := exists x : A, Q x |}.
  intro p.
  exists t.
  exact (H (injP.(injection) p)).
Qed.

End CoqLoad_2eefc5d24077.
