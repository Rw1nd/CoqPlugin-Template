(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: Reflect_false_sound_class
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_114b83abe020.
Require Import ExtLib.Tactics.Consider.

Lemma reflect_false_sound :
  forall (P Q : Prop) (b : bool),
    reflect P Q b -> b = false -> Q.
Proof.
  intros P Q b H Hb.
  destruct H.
  - discriminate Hb.
  - assumption.
Qed.

Lemma Reflect_to_reflect :
  forall (T : bool) (P Q : Prop),
    Reflect T P Q -> reflect P Q T.
Proof.
  intros T P Q H.
  exact (H : reflect P Q T).
Qed.


(* Extracted target lemma. *)
Lemma Reflect_false_sound_class :
  forall (T : bool) (P Q : Prop),
    Reflect T P Q -> T = false -> Q.
Proof.
  intros T P Q H HT.
  apply reflect_false_sound with (P := P) (b := T).
  - apply Reflect_to_reflect.
    exact H.
  - exact HT.
Qed.

End CoqLoad_114b83abe020.
