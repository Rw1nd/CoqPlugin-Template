(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: Any_transport
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b2becb651f3e.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma Any_transport :
  forall T U : Type, T = U -> Any T -> Any U.
Proof.
  intros T U H p.
  subst U.
  exact p.
Qed.

End CoqLoad_b2becb651f3e.
