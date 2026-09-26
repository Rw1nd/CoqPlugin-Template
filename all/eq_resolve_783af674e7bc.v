(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: T_as_RESOLVE_value
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_783af674e7bc.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma T_as_RESOLVE_value :
  forall (T : Type) (x : T), (x : RESOLVE T) = x.
Proof.
  intros T x.
  reflexivity.
Qed.

End CoqLoad_783af674e7bc.
