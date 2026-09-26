(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: exists_imp_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ad47b2831c99.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma exists_imp_intro
  (A : Type) (P : Prop) (Q : A -> Prop) (t : A) :
  (P -> Q t) -> P -> exists x : A, Q x.
Proof.
  intros H p.
  exists t.
  exact (H p).
Qed.

End CoqLoad_ad47b2831c99.
