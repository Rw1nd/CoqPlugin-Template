(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: nonempty_iff_not_snil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_450dac597dcb.
Parameter T : Type.

CoInductive stream : Type :=
| snil : stream
| scons : T -> stream -> stream.

Definition nonempty (s : stream) : Prop :=
  exists x xs, s = scons x xs.

Lemma stream_nonempty_inv :
  forall s, s <> snil -> exists x xs, s = scons x xs.
Proof.
  intros s H.
  destruct s as [|x xs].
  - exfalso. apply H. reflexivity.
  - exists x, xs. reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma nonempty_iff_not_snil :
  forall s, nonempty s <-> s <> snil.
Proof.
  intro s.
  split.
  - intros [x [xs H]].
    subst.
    discriminate.
  - intros H.
    unfold nonempty.
    apply stream_nonempty_inv.
    exact H.
Qed.

End CoqLoad_450dac597dcb.
