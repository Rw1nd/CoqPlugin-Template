(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: infinite_not_finite
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8c68745dba15.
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

Fixpoint snth (n : nat) (s : stream) : option T :=
  match n with
  | 0 =>
      match s with
      | snil => None
      | scons x _ => Some x
      end
  | S n' =>
      match s with
      | snil => None
      | scons _ xs => snth n' xs
      end
  end.

Fixpoint stake (n : nat) (s : stream) : stream :=
  match n with
  | 0 => snil
  | S n' =>
      match s with
      | snil => snil
      | scons x xs => scons x (stake n' xs)
      end
  end.

Fixpoint sdrop (n : nat) (s : stream) : stream :=
  match n with
  | 0 => s
  | S n' =>
      match s with
      | snil => snil
      | scons _ xs => sdrop n' xs
      end
  end.

Inductive finite : stream -> Prop :=
| finite_snil : finite snil
| finite_scons : forall x xs, finite xs -> finite (scons x xs).

CoInductive infinite : stream -> Prop :=
| infinite_scons : forall x xs, infinite xs -> infinite (scons x xs).

Lemma finite_not_infinite :
  forall s, finite s -> ~ infinite s.
Proof.
  intros s Hfin.
  induction Hfin as [|x xs Hfin IH].
  - intro Hinf. inversion Hinf.
  - intro Hinf. inversion Hinf; subst. apply IH. assumption.
Qed.


(* Extracted target lemma. *)
Lemma infinite_not_finite :
  forall s, infinite s -> ~ finite s.
Proof.
  intros s Hinf Hfin.
  apply (finite_not_infinite s Hfin Hinf).
Qed.

End CoqLoad_8c68745dba15.
