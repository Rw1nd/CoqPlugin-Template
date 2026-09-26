(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b8b4e35bdad2.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_true (P : Prop) : Injective P.
Proof.
  refine {| result := True |}.
  intro p.
  exact I.
Qed.

End CoqLoad_b8b4e35bdad2.
