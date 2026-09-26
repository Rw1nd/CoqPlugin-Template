(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: agree_upto_smap
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d4dacf9b6672.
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

Lemma shd_stl_reconstruct :
  forall s x xs,
    shd s = Some x ->
    stl s = Some xs ->
    s = scons x xs.
Proof.
  intros s x xs Hh Ht.
  destruct s as [|y ys].
  - discriminate Hh.
  - inversion Hh. inversion Ht. reflexivity.
Qed.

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

Lemma snth_0_snil :
  snth 0 snil = None.
Proof.
  reflexivity.
Qed.

Lemma snth_S_snil :
  forall n, snth (S n) snil = None.
Proof.
  intro n.
  reflexivity.
Qed.

Lemma stake_0 :
  forall s, stake 0 s = snil.
Proof.
  intro s.
  reflexivity.
Qed.

Lemma stake_S_snil :
  forall n, stake (S n) snil = snil.
Proof.
  intro n.
  reflexivity.
Qed.

Lemma stake_S_scons :
  forall n x xs, stake (S n) (scons x xs) = scons x (stake n xs).
Proof.
  intros n x xs.
  reflexivity.
Qed.

Inductive finite : stream -> Prop :=
| finite_snil : finite snil
| finite_scons : forall x xs, finite xs -> finite (scons x xs).

CoInductive infinite : stream -> Prop :=
| infinite_scons : forall x xs, infinite xs -> infinite (scons x xs).

CoInductive bisim : stream -> stream -> Prop :=
| bisim_snil : bisim snil snil
| bisim_scons : forall x xs ys, bisim xs ys -> bisim (scons x xs) (scons x ys).

Lemma bisim_snil_inv_r :
  forall s, bisim s snil -> s = snil.
Proof.
  intros s H.
  inversion H.
  reflexivity.
Qed.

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

CoFixpoint smap (f : T -> T) (s : stream) : stream :=
  match s with
  | snil => snil
  | scons x xs => scons (f x) (smap f xs)
  end.

Lemma smap_scons :
  forall f x xs, smap f (scons x xs) = scons (f x) (smap f xs).
Proof.
  intros f x xs.
  apply shd_stl_reconstruct with (x := f x) (xs := smap f xs).
  - unfold shd.
    unfold smap.
    simpl. reflexivity.
  - unfold stl.
    unfold smap.
    simpl. reflexivity.
Qed.

Lemma snth_smap :
  forall (f : T -> T) n s,
    snth n (smap f s) =
    match snth n s with
    | None => None
    | Some x => Some (f x)
    end.
Proof.
  intros f n s.
  revert s.
  induction n as [|n IH]; intros s.
  - destruct s as [|x xs]; reflexivity.
  - destruct s as [|x xs].
    + reflexivity.
    + simpl. apply IH.
Qed.

Lemma smap_snil :
  forall f, smap f snil = snil.
Proof.
  intro f.
  apply bisim_snil_inv_r.
  apply pointwise_eq_bisim.
  intro n.
  destruct n as [|n'].
  - rewrite (snth_smap f 0 snil). rewrite snth_0_snil. reflexivity.
  - rewrite (snth_smap f (S n') snil). rewrite snth_S_snil. reflexivity.
Qed.

Lemma stake_smap :
  forall (f : T -> T) n s,
    stake n (smap f s) = smap f (stake n s).
Proof.
  intros f n s.
  revert s.
  induction n as [|n IH]; intros s.
  - rewrite (stake_0 (smap f s)).
    rewrite (stake_0 s).
    rewrite smap_snil.
    reflexivity.
  - destruct s as [|x xs].
    + rewrite smap_snil. rewrite stake_S_snil. rewrite smap_snil. reflexivity.
    + rewrite smap_scons.
      rewrite stake_S_scons.
      rewrite stake_S_scons.
      rewrite smap_scons.
      f_equal.
      apply IH.
Qed.


(* Extracted target lemma. *)
Lemma agree_upto_smap :
  forall (f : T -> T) n s1 s2,
    agree_upto n s1 s2 ->
    agree_upto n (smap f s1) (smap f s2).
Proof.
  intros f n s1 s2 H.
  unfold agree_upto in *.
  rewrite (stake_smap f n s1).
  rewrite (stake_smap f n s2).
  now rewrite H.
Qed.

End CoqLoad_d4dacf9b6672.
