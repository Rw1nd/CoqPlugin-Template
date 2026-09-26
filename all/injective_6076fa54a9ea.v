(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_or_intro_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6076fa54a9ea.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_or_intro_left (P Q R : Prop) :
  (P -> Q) -> Injective P.
Proof.
  intro HPQ.
  refine {| result := Q \/ R |}.
  intro p.
  left.
  exact (HPQ p).
Qed.

End CoqLoad_6076fa54a9ea.
