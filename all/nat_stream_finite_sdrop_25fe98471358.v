(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: finite_sdrop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_25fe98471358.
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

Lemma finite_tail :
  forall x xs, finite (scons x xs) -> finite xs.
Proof.
  intros x xs H.
  inversion H; subst.
  assumption.
Qed.


(* Extracted target lemma. *)
Lemma finite_sdrop :
  forall n s, finite s -> finite (sdrop n s).
Proof.
  induction n as [|n IH]; intros s Hfin.
  - simpl. exact Hfin.
  - destruct s as [|x xs].
    + simpl. constructor.
    + simpl. apply IH. apply finite_tail with (x := x). exact Hfin.
Qed.

End CoqLoad_25fe98471358.
