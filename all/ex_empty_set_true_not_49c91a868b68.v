(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Empty_set_has_no_element
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_49c91a868b68.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Empty_set_has_no_element : ~(exists x : Empty_set, True).
Proof.
  intros [x H].
  destruct x.
Qed.

End CoqLoad_49c91a868b68.
