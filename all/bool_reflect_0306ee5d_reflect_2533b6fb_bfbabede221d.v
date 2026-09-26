(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: Reflect_to_reflect
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bfbabede221d.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma Reflect_to_reflect :
  forall (T : bool) (P Q : Prop),
    Reflect T P Q -> reflect P Q T.
Proof.
  intros T P Q H.
  exact (H : reflect P Q T).
Qed.

End CoqLoad_bfbabede221d.
