(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_contrapositive
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3390c42d9d27.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_contrapositive (P : Prop) (injP : Injective P) :
  (~ injP.(result)) -> ~ P.
Proof.
  intros Hnot p.
  exact (Hnot (injP.(injection) p)).
Qed.

End CoqLoad_3390c42d9d27.
