(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_and_left_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7af85c9695bb.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_and_left_iff :
  forall (T : Type) (P : Prop), Any T /\ P <-> P.
Proof.
  intros T P.
  split.
  - intros [H HP].
    exact HP.
  - intro HP.
    split.
    + constructor.
    + exact HP.
Qed.

End CoqLoad_7af85c9695bb.
