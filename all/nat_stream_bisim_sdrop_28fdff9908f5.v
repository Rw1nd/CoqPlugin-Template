(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: bisim_sdrop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_28fdff9908f5.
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

Lemma snth_sdrop :
  forall i k s,
    snth i (sdrop k s) = snth (k + i) s.
Proof.
  induction k as [|k IH].
  - reflexivity.
  - destruct s as [|x xs].
    + destruct i; reflexivity.
    + simpl. apply IH.
Qed.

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

Theorem bisim_pointwise_eq :
  forall s1 s2, bisim s1 s2 -> pointwise_eq s1 s2.
Proof.
  intros s1 s2 H n.
  revert s1 s2 H.
  induction n as [|n IH]; intros s1 s2 H.
  - destruct H as [|x xs ys Hxy].
    + reflexivity.
    + reflexivity.
  - destruct H as [|x xs ys Hxy].
    + reflexivity.
    + simpl. apply IH. exact Hxy.
Qed.

Theorem pointwise_eq_bisim :
  forall s1 s2, pointwise_eq s1 s2 -> bisim s1 s2.
Proof.
  cofix CH.
  intros s1 s2 H.
  destruct s1 as [|x1 xs1], s2 as [|x2 xs2].
  - constructor.
  - specialize (H 0). simpl in H. discriminate H.
  - specialize (H 0). simpl in H. discriminate H.
  - pose proof (H 0) as H0.
    simpl in H0.
    inversion H0; subst.
    constructor.
    apply CH.
    intro n.
    specialize (H (S n)).
    simpl in H.
    exact H.
Qed.

Definition agree_upto (n : nat) (s1 s2 : stream) : Prop :=
  stake n s1 = stake n s2.

Lemma pointwise_eq_sdrop :
  forall n s1 s2,
    pointwise_eq s1 s2 ->
    pointwise_eq (sdrop n s1) (sdrop n s2).
Proof.
  intros n s1 s2 H m.
  rewrite (snth_sdrop m n s1).
  rewrite (snth_sdrop m n s2).
  apply H.
Qed.


(* Extracted target lemma. *)
Theorem bisim_sdrop :
  forall n s1 s2, bisim s1 s2 -> bisim (sdrop n s1) (sdrop n s2).
Proof.
  intros n s1 s2 H.
  apply pointwise_eq_bisim.
  apply pointwise_eq_sdrop.
  apply bisim_pointwise_eq.
  exact H.
Qed.

End CoqLoad_28fdff9908f5.
