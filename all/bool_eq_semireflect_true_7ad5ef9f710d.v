(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: SemiReflect_true_sound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7ad5ef9f710d.
Require Import ExtLib.Tactics.Consider.

Lemma semi_reflect_sound_true :
  forall (P : Prop) (b : bool),
    semi_reflect P b -> b = true -> P.
Proof.
  intros P b H Hb.
  destruct H.
  - assumption.
  - discriminate Hb.
Qed.

Lemma SemiReflect_to_semi_reflect :
  forall (T : bool) (P : Prop),
    SemiReflect T P -> semi_reflect P T.
Proof.
  intros T P H.
  exact (H : semi_reflect P T).
Qed.


(* Extracted target lemma. *)
Lemma SemiReflect_true_sound :
  forall (T : bool) (P : Prop),
    SemiReflect T P -> T = true -> P.
Proof.
  intros T P H HT.
  apply semi_reflect_sound_true with (b := T).
  - apply SemiReflect_to_semi_reflect.
    exact H.
  - exact HT.
Qed.

End CoqLoad_7ad5ef9f710d.
