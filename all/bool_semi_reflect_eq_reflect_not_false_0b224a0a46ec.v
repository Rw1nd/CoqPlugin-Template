(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: semi_reflect_upgrade_compl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0b224a0a46ec.
Require Import ExtLib.Tactics.Consider.

Lemma semi_reflect_upgrade :
  forall (P Q : Prop) (b : bool),
    semi_reflect P b -> (b = false -> Q) -> reflect P Q b.
Proof.
  intros P Q b H Hf.
  destruct H.
  - apply reflect_true.
    assumption.
  - apply reflect_false.
    apply Hf.
    reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma semi_reflect_upgrade_compl :
  forall (P : Prop) (b : bool),
    semi_reflect P b -> (b = false -> ~ P) -> reflect P (~ P) b.
Proof.
  intros P b H Hf.
  apply semi_reflect_upgrade with (b := b).
  - exact H.
  - exact Hf.
Qed.

End CoqLoad_0b224a0a46ec.
