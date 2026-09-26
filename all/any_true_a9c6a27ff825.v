(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_elim_True
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a9c6a27ff825.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_elim_True : forall T : Type, Any T -> True.
Proof.
  intros T _.
  exact I.
Qed.

End CoqLoad_a9c6a27ff825.
