(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_on_unit
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4c8bff9e937a.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_on_unit : Any unit.
Proof.
  constructor.
Qed.

End CoqLoad_4c8bff9e937a.
