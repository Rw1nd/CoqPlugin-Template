(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: RESOLVE_as_T_value
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_711ae1a92ff1.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma RESOLVE_as_T_value :
  forall (T : Type) (x : RESOLVE T), (x : T) = x.
Proof.
  intros T x.
  reflexivity.
Qed.

End CoqLoad_711ae1a92ff1.
