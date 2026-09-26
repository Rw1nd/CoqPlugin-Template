(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_exists_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1af67959c0f5.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.

Lemma Any_intro : forall T : Type, Any T.
Proof.
  intro T.
  constructor.
Qed.


(* Extracted target lemma. *)
Lemma Any_exists_iff :
  forall (T : Type) (P : Prop), (exists p : Any T, P) <-> P.
Proof.
  intros T P.
  split.
  - intros [p HP].
    exact HP.
  - intro HP.
    exists (Any_intro T).
    exact HP.
Qed.

End CoqLoad_1af67959c0f5.
