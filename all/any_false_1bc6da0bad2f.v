(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_does_not_uniformly_produce_element
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1bc6da0bad2f.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.

Lemma Any_intro : forall T : Type, Any T.
Proof.
  intro T.
  constructor.
Qed.


(* Extracted target lemma. *)
Lemma Any_does_not_uniformly_produce_element :
  (forall T : Type, Any T -> T) -> False.
Proof.
  intro H.
  specialize (H Empty_set (Any_intro Empty_set)).
  destruct H.
Qed.

End CoqLoad_1bc6da0bad2f.
