(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_or_intro_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1cb66b23300f.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_or_intro_right (P Q R : Prop) :
  (P -> Q) -> Injective P.
Proof.
  intro HPQ.
  refine {| result := R \/ Q |}.
  intro p.
  right.
  exact (HPQ p).
Qed.

End CoqLoad_1cb66b23300f.
