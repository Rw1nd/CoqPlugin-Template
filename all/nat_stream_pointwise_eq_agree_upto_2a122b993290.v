(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: pointwise_eq_agree_upto
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2a122b993290.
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

CoInductive bisim : stream -> stream -> Prop :=
| bisim_snil : bisim snil snil
| bisim_scons : forall x xs ys, bisim xs ys -> bisim (scons x xs) (scons x ys).

Definition pointwise_eq (s1 s2 : stream) : Prop :=
  forall n, snth n s1 = snth n s2.

Definition agree_upto (n : nat) (s1 s2 : stream) : Prop :=
  stake n s1 = stake n s2.


(* Extracted target lemma. *)
Lemma pointwise_eq_agree_upto :
  forall n s1 s2, pointwise_eq s1 s2 -> agree_upto n s1 s2.
Proof.
  induction n as [|n IH]; intros s1 s2 H.
  - unfold agree_upto in *; reflexivity.
  - destruct s1 as [|x1 xs1], s2 as [|x2 xs2].
    + unfold agree_upto in *; reflexivity.
    + unfold agree_upto in *; specialize (H 0). simpl in H. discriminate H.
    + unfold agree_upto in *; specialize (H 0). simpl in H. discriminate H.
    + pose proof (H 0) as H0.
      simpl in H0.
      inversion H0; subst.
      unfold agree_upto in *.
      simpl.
      f_equal.
      apply IH.
      intro m.
      specialize (H (S m)).
      simpl in H.
      exact H.
Qed.

End CoqLoad_2a122b993290.
