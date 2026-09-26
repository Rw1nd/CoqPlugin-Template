(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_778c18f392dd.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_intro : forall T : Type, Any T.
Proof.
  intro T.
  constructor.
Qed.

End CoqLoad_778c18f392dd.
