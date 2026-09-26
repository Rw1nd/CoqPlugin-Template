(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_arrow_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_92f112ee4892.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_arrow_iff :
  forall (T : Type) (P : Prop), (Any T -> P) <-> P.
Proof.
  intros T P.
  split.
  - intro H.
    apply H.
    constructor.
  - intro HP.
    intro H.
    exact HP.
Qed.

End CoqLoad_92f112ee4892.
