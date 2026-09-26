(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: stream_nonempty_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3034c98d3d67.
Parameter T : Type.

CoInductive stream : Type :=
| snil : stream
| scons : T -> stream -> stream.

Definition nonempty (s : stream) : Prop :=
  exists x xs, s = scons x xs.


(* Extracted target lemma. *)
Lemma stream_nonempty_inv :
  forall s, s <> snil -> exists x xs, s = scons x xs.
Proof.
  intros s H.
  destruct s as [|x xs].
  - exfalso. apply H. reflexivity.
  - exists x, xs. reflexivity.
Qed.

End CoqLoad_3034c98d3d67.
