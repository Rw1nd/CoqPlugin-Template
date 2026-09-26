(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: RESOLVE_fun_type_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_50617a5fe40c.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma RESOLVE_fun_type_eq :
  forall T U : Type, (RESOLVE T -> RESOLVE U) = (T -> U).
Proof.
  intros T U.
  reflexivity.
Qed.

End CoqLoad_50617a5fe40c.
