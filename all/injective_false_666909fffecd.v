(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_ex_falso
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_666909fffecd.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_ex_falso (P : Prop) : Injective False.
Proof.
  refine {| result := P |}.
  intro H.
  destruct H.
Qed.

End CoqLoad_666909fffecd.
