(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: snil_scons_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7328662ce703.
Parameter T : Type.

CoInductive stream : Type :=
| snil : stream
| scons : T -> stream -> stream.

Definition nonempty (s : stream) : Prop :=
  exists x xs, s = scons x xs.


(* Extracted target lemma. *)
Lemma snil_scons_neq :
  forall x xs, snil <> scons x xs.
Proof.
  intros x xs H.
  discriminate H.
Qed.

End CoqLoad_7328662ce703.
