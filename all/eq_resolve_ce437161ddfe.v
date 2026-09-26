(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: RESOLVE_idempotent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ce437161ddfe.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma RESOLVE_idempotent : forall T : Type, RESOLVE (RESOLVE T) = RESOLVE T.
Proof.
  intro T.
  reflexivity.
Qed.

End CoqLoad_ce437161ddfe.
