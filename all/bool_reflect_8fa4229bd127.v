(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_weaken_prop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8fa4229bd127.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_weaken_prop :
  forall (P P' Q Q' : Prop) (b : bool),
    (P -> P') -> (Q -> Q') -> reflect P Q b -> reflect P' Q' b.
Proof.
  intros P P' Q Q' b HP HQ H.
  destruct H.
  - apply reflect_true.
    apply HP.
    assumption.
  - apply reflect_false.
    apply HQ.
    assumption.
Qed.

End CoqLoad_8fa4229bd127.
