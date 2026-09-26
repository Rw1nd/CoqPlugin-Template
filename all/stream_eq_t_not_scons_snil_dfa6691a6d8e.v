(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: scons_snil_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dfa6691a6d8e.
Parameter T : Type.

CoInductive stream : Type :=
| snil : stream
| scons : T -> stream -> stream.

Definition nonempty (s : stream) : Prop :=
  exists x xs, s = scons x xs.


(* Extracted target lemma. *)
Lemma scons_snil_neq :
  forall x xs, scons x xs <> snil.
Proof.
  intros x xs H.
  discriminate H.
Qed.

End CoqLoad_dfa6691a6d8e.
