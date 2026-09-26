(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_ignore
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_52d3fe8f69fc.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_ignore :
  forall (T : Type) (P : Prop), P -> Any T -> P.
Proof.
  intros T P HP _.
  exact HP.
Qed.

End CoqLoad_52d3fe8f69fc.
