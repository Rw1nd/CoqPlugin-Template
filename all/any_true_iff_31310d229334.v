(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_iff_True
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_31310d229334.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_iff_True : forall T : Type, Any T <-> True.
Proof.
  intros T.
  split.
  - intro H.
    exact I.
  - intro H.
    constructor.
Qed.

End CoqLoad_31310d229334.
