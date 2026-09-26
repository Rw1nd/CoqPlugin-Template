(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: implication_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5b8683e2be3f.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma implication_trans (P Q R : Prop) : (P -> Q) -> (Q -> R) -> P -> R.
Proof.
  intros HPQ HQR p.
  exact (HQR (HPQ p)).
Qed.

End CoqLoad_5b8683e2be3f.
