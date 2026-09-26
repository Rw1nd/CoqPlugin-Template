(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: smap_sapp
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f06d73a9c927.
Parameter T : Type.

CoInductive stream : Type :=
| snil : stream
| scons : T -> stream -> stream.

Definition nonempty (s : stream) : Prop :=
  exists x xs, s = scons x xs.

Lemma stream_cases :
  forall s : stream, s = snil \/ exists x xs, s = scons x xs.
Proof.
  intros s.
  destruct s as [|x xs].
  - left. reflexivity.
  - right. exists x, xs. reflexivity.
Qed.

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

Lemma shd_scons :
  forall x xs, shd (scons x xs) = Some x.
Proof.
  intros x xs.
  reflexivity.
Qed.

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

Theorem bisim_refl :
  forall s, bisim s s.
Proof.
  cofix CH.
  intro s.
  destruct s as [|x xs].
  - constructor.
  - constructor. apply CH.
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

CoFixpoint sapp (s1 s2 : stream) : stream :=
  match s1 with
  | snil => s2
  | scons x xs => scons x (sapp xs s2)
  end.

Lemma sapp_snil_l :
  forall s, sapp snil s = s.
Proof.
  intro s.
  destruct s as [|x xs].
  - destruct (stream_cases (sapp snil snil)) as [Hs | [y [ys Hys]]].
    + exact Hs.
    + assert (Hshd : shd (sapp snil snil) = None).
      {
        unfold shd.
        unfold sapp.
        simpl. reflexivity.
      }
      rewrite Hys in Hshd.
      rewrite shd_scons in Hshd.
      discriminate Hshd.
  - apply shd_stl_reconstruct with (s := sapp snil (scons x xs)) (x := x) (xs := xs).
    + unfold shd.
      unfold sapp.
      simpl. reflexivity.
    + unfold stl.
      unfold sapp.
      simpl. reflexivity.
Qed.

Lemma sapp_scons :
  forall x s1 s2, sapp (scons x s1) s2 = scons x (sapp s1 s2).
Proof.
  intros x s1 s2.
  apply shd_stl_reconstruct
    with (s := sapp (scons x s1) s2) (x := x) (xs := sapp s1 s2).
  - unfold shd.
    unfold sapp.
    simpl. reflexivity.
  - unfold stl.
    unfold sapp.
    simpl. reflexivity.
Qed.


(* Extracted target lemma. *)
Theorem smap_sapp :
  forall (f : T -> T) s1 s2,
    bisim (smap f (sapp s1 s2)) (sapp (smap f s1) (smap f s2)).
Proof.
  cofix CH.
  intros f s1 s2.
  destruct s1 as [|x xs].
  - rewrite (sapp_snil_l s2).
    rewrite smap_snil.
    rewrite (sapp_snil_l (smap f s2)).
    apply bisim_refl.
  - rewrite (sapp_scons x xs s2).
    rewrite (smap_scons f x (sapp xs s2)).
    rewrite (smap_scons f x xs).
    rewrite (sapp_scons (f x) (smap f xs) (smap f s2)).
    constructor.
    apply CH.
Qed.

End CoqLoad_f06d73a9c927.
