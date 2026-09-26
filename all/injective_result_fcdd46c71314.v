(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_compose
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fcdd46c71314.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_compose (P : Prop) (injP : Injective P)
  (injQ : Injective (injP.(result))) : Injective P.
Proof.
  refine {| result := injQ.(result) |}.
  intro p.
  exact (injQ.(injection) (injP.(injection) p)).
Qed.

End CoqLoad_fcdd46c71314.
