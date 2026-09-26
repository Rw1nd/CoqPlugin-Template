(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_to_any
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1b16a7d3a576.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_to_any : forall T U : Type, Any T -> Any U.
Proof.
  intros T U _.
  constructor.
Qed.

End CoqLoad_1b16a7d3a576.
