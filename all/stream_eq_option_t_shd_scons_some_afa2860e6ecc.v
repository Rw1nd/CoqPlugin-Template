(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: shd_scons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_afa2860e6ecc.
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
Lemma shd_scons :
  forall x xs, shd (scons x xs) = Some x.
Proof.
  intros x xs.
  reflexivity.
Qed.

End CoqLoad_afa2860e6ecc.
