(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: iff_reflexive
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c364e1385f5.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma iff_reflexive (P : Prop) : P <-> P.
Proof.
  split; intro p; exact p.
Qed.

End CoqLoad_3c364e1385f5.
