(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_and_right_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bbb9abfbee8a.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_and_right_iff :
  forall (T : Type) (P : Prop), P /\ Any T <-> P.
Proof.
  intros T P.
  split.
  - intros [HP H].
    exact HP.
  - intro HP.
    split.
    + exact HP.
    + constructor.
Qed.

End CoqLoad_bbb9abfbee8a.
