(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_22_theories_Core_Any.v
   Target lemma: True_to_Any
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ffccc5a2c981.
Definition RESOLVE (T : Type) : Type := T.

Class Any (T : Type) : Prop := {}.


(* Extracted target lemma. *)
Lemma True_to_Any : forall T : Type, True -> Any T.
Proof.
  intros T _.
  constructor.
Qed.

End CoqLoad_ffccc5a2c981.
