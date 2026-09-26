(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_on_Empty_set
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4d5e13885738.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_on_Empty_set : Any Empty_set.
Proof.
  constructor.
Qed.

End CoqLoad_4d5e13885738.
