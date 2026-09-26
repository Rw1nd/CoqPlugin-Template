(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_compl_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ee2d3c55c739.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_compl_false_iff :
  forall (P : Prop) (b : bool),
    reflect P (~ P) b -> (b = false <-> ~ P).
Proof.
  intros P b H.
  split.
  - intro Hb.
    destruct H as [HP | HnP].
    + discriminate Hb.
    + exact HnP.
  - intro HnP.
    destruct H as [HP | HnP'].
    + exfalso.
      apply HnP.
      exact HP.
    + reflexivity.
Qed.

End CoqLoad_ee2d3c55c739.
