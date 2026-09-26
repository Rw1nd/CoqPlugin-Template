(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_compl_false_complete
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_92e4605ecb0e.
Require Import ExtLib.Tactics.Consider.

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


(* Extracted target lemma. *)
Lemma reflect_compl_false_complete :
  forall (P : Prop) (b : bool),
    reflect P (~ P) b -> ~ P -> b = false.
Proof.
  intros P b H HnP.
  apply (proj2 (reflect_compl_false_iff P b H)).
  exact HnP.
Qed.

End CoqLoad_92e4605ecb0e.
