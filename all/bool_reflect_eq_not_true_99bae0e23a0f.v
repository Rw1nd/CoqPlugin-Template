(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_compl_true_complete
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_99bae0e23a0f.
Require Import ExtLib.Tactics.Consider.

Lemma reflect_compl_true_iff :
  forall (P : Prop) (b : bool),
    reflect P (~ P) b -> (b = true <-> P).
Proof.
  intros P b H.
  split.
  - intro Hb.
    destruct H as [HP | HnP].
    + exact HP.
    + discriminate Hb.
  - intro HP.
    destruct H as [HP' | HnP].
    + reflexivity.
    + exfalso.
      apply HnP.
      exact HP.
Qed.


(* Extracted target lemma. *)
Lemma reflect_compl_true_complete :
  forall (P : Prop) (b : bool),
    reflect P (~ P) b -> P -> b = true.
Proof.
  intros P b H HP.
  apply (proj2 (reflect_compl_true_iff P b H)).
  exact HP.
Qed.

End CoqLoad_99bae0e23a0f.
