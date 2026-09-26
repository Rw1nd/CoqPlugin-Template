(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_negb_swap
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cc6f734b1d1f.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma reflect_negb_swap :
  forall (P Q : Prop) (b : bool),
    reflect P Q b -> reflect Q P (negb b).
Proof.
  intros P Q b H.
  destruct H.
  - simpl.
    apply reflect_false.
    assumption.
  - simpl.
    apply reflect_true.
    assumption.
Qed.

End CoqLoad_cc6f734b1d1f.
