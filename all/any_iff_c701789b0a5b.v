(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_param_irrelevant
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c701789b0a5b.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_param_irrelevant : forall T U : Type, Any T <-> Any U.
Proof.
  intros T U.
  split.
  - intro H.
    constructor.
  - intro H.
    constructor.
Qed.

End CoqLoad_c701789b0a5b.
