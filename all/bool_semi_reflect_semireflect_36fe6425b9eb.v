(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: SemiReflect_to_semi_reflect
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_36fe6425b9eb.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma SemiReflect_to_semi_reflect :
  forall (T : bool) (P : Prop),
    SemiReflect T P -> semi_reflect P T.
Proof.
  intros T P H.
  exact (H : semi_reflect P T).
Qed.

End CoqLoad_36fe6425b9eb.
