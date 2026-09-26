(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: agree_upto_all_bisim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_711e5591c68a.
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

Lemma snth_stake_exact :
  forall n s,
    snth n (stake (S n) s) = snth n s.
Proof.
  induction n as [|n IH]; intros s.
  - destruct s as [|x xs]; reflexivity.
  - destruct s as [|x xs].
    + reflexivity.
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

Lemma agree_upto_all_pointwise_eq :
  forall s1 s2,
    (forall n, agree_upto (S n) s1 s2) ->
    pointwise_eq s1 s2.
Proof.
  intros s1 s2 H n.
  specialize (H n).
  unfold agree_upto in H.
  rewrite <- (snth_stake_exact n s1).
  rewrite H.
  apply snth_stake_exact.
Qed.


(* Extracted target lemma. *)
Theorem agree_upto_all_bisim :
  forall s1 s2,
    (forall n, agree_upto (S n) s1 s2) ->
    bisim s1 s2.
Proof.
  intros s1 s2 H.
  apply pointwise_eq_bisim.
  apply agree_upto_all_pointwise_eq.
  exact H.
Qed.

End CoqLoad_711e5591c68a.
