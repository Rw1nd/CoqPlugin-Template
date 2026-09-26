(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_does_not_imply_inhabited_counterexample
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6ee96b0cb46a.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.

Lemma Any_on_Empty_set : Any Empty_set.
Proof.
  constructor.
Qed.

Lemma Empty_set_has_no_element : ~(exists x : Empty_set, True).
Proof.
  intros [x H].
  destruct x.
Qed.


(* Extracted target lemma. *)
Lemma Any_does_not_imply_inhabited_counterexample :
  Any Empty_set /\ ~(exists x : Empty_set, True).
Proof.
  split.
  - apply Any_on_Empty_set.
  - apply Empty_set_has_no_element.
Qed.

End CoqLoad_6ee96b0cb46a.
