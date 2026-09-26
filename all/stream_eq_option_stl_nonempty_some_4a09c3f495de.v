(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: stl_some_nonempty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4a09c3f495de.
Parameter T : Type.

CoInductive stream : Type :=
| snil : stream
| scons : T -> stream -> stream.

Definition nonempty (s : stream) : Prop :=
  exists x xs, s = scons x xs.

Definition shd (s : stream) : option T :=
  match s with
  | snil => None
  | scons x _ => Some x
  end.

Definition stl (s : stream) : option stream :=
  match s with
  | snil => None
  | scons _ xs => Some xs
  end.


(* Extracted target lemma. *)
Lemma stl_some_nonempty :
  forall s xs, stl s = Some xs -> nonempty s.
Proof.
  intros s xs H.
  destruct s as [|y ys].
  - discriminate H.
  - exists y, ys. reflexivity.
Qed.

End CoqLoad_4a09c3f495de.
