(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_forall_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8f37640c066f.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_forall_iff :
  forall (T : Type) (P : Prop), (forall p : Any T, P) <-> P.
Proof.
  intros T P.
  split.
  - intro H.
    apply H.
    constructor.
  - intro HP.
    intro p.
    exact HP.
Qed.

End CoqLoad_8f37640c066f.
