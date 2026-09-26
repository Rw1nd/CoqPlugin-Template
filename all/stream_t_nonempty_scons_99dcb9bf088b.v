(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: nonempty_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_99dcb9bf088b.
Parameter T : Type.

CoInductive stream : Type :=
| snil : stream
| scons : T -> stream -> stream.

Definition nonempty (s : stream) : Prop :=
  exists x xs, s = scons x xs.


(* Extracted target lemma. *)
Lemma nonempty_cons :
  forall x xs, nonempty (scons x xs).
Proof.
  intros x xs.
  exists x, xs.
  reflexivity.
Qed.

End CoqLoad_99dcb9bf088b.
