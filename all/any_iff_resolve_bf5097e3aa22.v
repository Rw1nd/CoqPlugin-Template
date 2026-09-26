(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_RESOLVE_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bf5097e3aa22.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_RESOLVE_iff : forall T : Type, Any (RESOLVE T) <-> Any T.
Proof.
  intro T.
  split.
  - intro H.
    exact H.
  - intro H.
    exact H.
Qed.

End CoqLoad_bf5097e3aa22.
