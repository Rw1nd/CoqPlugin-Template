(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_transport_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_54b0ada18e78.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_transport_iff :
  forall (P P' Q Q' : Prop) (b : bool),
    (P <-> P') -> (Q <-> Q') -> reflect P Q b -> reflect P' Q' b.
Proof.
  intros P P' Q Q' b HPP' HQQ' H.
  destruct H.
  - apply reflect_true.
    apply (proj1 HPP').
    assumption.
  - apply reflect_false.
    apply (proj1 HQQ').
    assumption.
Qed.

End CoqLoad_54b0ada18e78.
