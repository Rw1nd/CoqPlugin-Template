(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: Reflect_true_sound_class
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cc9bea23043f.
Require Import ExtLib.Tactics.Consider.

Lemma reflect_true_sound :
  forall (P Q : Prop) (b : bool),
    reflect P Q b -> b = true -> P.
Proof.
  intros P Q b H Hb.
  destruct H.
  - assumption.
  - discriminate Hb.
Qed.

Lemma Reflect_to_reflect :
  forall (T : bool) (P Q : Prop),
    Reflect T P Q -> reflect P Q T.
Proof.
  intros T P Q H.
  exact (H : reflect P Q T).
Qed.


(* Extracted target lemma. *)
Lemma Reflect_true_sound_class :
  forall (T : bool) (P Q : Prop),
    Reflect T P Q -> T = true -> P.
Proof.
  intros T P Q H HT.
  apply reflect_true_sound with (Q := Q) (b := T).
  - apply Reflect_to_reflect.
    exact H.
  - exact HT.
Qed.

End CoqLoad_cc9bea23043f.
