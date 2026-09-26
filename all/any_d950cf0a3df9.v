(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d950cf0a3df9.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_elim :
  forall (T : Type) (P : Prop), (Any T -> P) -> P.
Proof.
  intros T P H.
  apply H.
  constructor.
Qed.

End CoqLoad_d950cf0a3df9.
