(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: stl_snil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b7851f4336d5.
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
Lemma stl_snil :
  stl snil = None.
Proof.
  reflexivity.
Qed.

End CoqLoad_b7851f4336d5.
