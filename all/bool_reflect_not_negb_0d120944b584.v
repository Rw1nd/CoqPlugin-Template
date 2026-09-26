(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_negb_compl_swap
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0d120944b584.
Require Import ExtLib.Tactics.Consider.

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


(* Extracted target lemma. *)
Lemma reflect_negb_compl_swap :
  forall (P : Prop) (b : bool),
    reflect P (~ P) b -> reflect (~ P) P (negb b).
Proof.
  intros P b H.
  apply reflect_negb_swap.
  exact H.
Qed.

End CoqLoad_0d120944b584.
