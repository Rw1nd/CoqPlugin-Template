(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: RESOLVE_type_transport
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4a5e600a0f28.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma RESOLVE_type_transport :
  forall T U : Type, T = U -> RESOLVE T = RESOLVE U.
Proof.
  intros T U H.
  subst U.
  reflexivity.
Qed.

End CoqLoad_4a5e600a0f28.
