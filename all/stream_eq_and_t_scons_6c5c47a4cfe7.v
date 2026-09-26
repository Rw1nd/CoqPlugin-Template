(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: scons_inj
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6c5c47a4cfe7.
Parameter T : Type.

CoInductive stream : Type :=
| snil : stream
| scons : T -> stream -> stream.

Definition nonempty (s : stream) : Prop :=
  exists x xs, s = scons x xs.


(* Extracted target lemma. *)
Lemma scons_inj :
  forall x y xs ys, scons x xs = scons y ys -> x = y /\ xs = ys.
Proof.
  intros x y xs ys H.
  inversion H; subst.
  split; reflexivity.
Qed.

End CoqLoad_6c5c47a4cfe7.
