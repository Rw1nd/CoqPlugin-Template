(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: stream_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ce9695b45cb9.
Parameter T : Type.

CoInductive stream : Type :=
| snil : stream
| scons : T -> stream -> stream.

Definition nonempty (s : stream) : Prop :=
  exists x xs, s = scons x xs.


(* Extracted target lemma. *)
Lemma stream_cases :
  forall s : stream, s = snil \/ exists x xs, s = scons x xs.
Proof.
  intros s.
  destruct s as [|x xs].
  - left. reflexivity.
  - right. exists x, xs. reflexivity.
Qed.

End CoqLoad_ce9695b45cb9.
