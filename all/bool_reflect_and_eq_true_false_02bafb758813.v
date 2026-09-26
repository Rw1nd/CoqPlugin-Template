(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: reflect_bool_sound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_02bafb758813.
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

Lemma reflect_false_sound :
  forall (P Q : Prop) (b : bool),
    reflect P Q b -> b = false -> Q.
Proof.
  intros P Q b H Hb.
  destruct H.
  - discriminate Hb.
  - assumption.
Qed.


(* Extracted target lemma. *)
Lemma reflect_bool_sound :
  forall (P Q : Prop) (b : bool),
    reflect P Q b -> (b = true -> P) /\ (b = false -> Q).
Proof.
  intros P Q b H.
  split.
  - intro Hb.
    apply reflect_true_sound with (Q := Q) (b := b).
    + exact H.
    + exact Hb.
  - intro Hb.
    apply reflect_false_sound with (P := P) (b := b).
    + exact H.
    + exact Hb.
Qed.

End CoqLoad_02bafb758813.
