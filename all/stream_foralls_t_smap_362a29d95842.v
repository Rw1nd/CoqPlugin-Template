(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: ForallS_smap
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_362a29d95842.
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

CoFixpoint sapp (s1 s2 : stream) : stream :=
  match s1 with
  | snil => s2
  | scons x xs => scons x (sapp xs s2)
  end.

CoFixpoint srepeat (x : T) : stream :=
  scons x (srepeat x).

CoInductive ForallS (P : T -> Prop) : stream -> Prop :=
| ForallS_snil : ForallS P snil
| ForallS_scons : forall x xs, P x -> ForallS P xs -> ForallS P (scons x xs).

Inductive ExistsS (P : T -> Prop) : stream -> Prop :=
| ExistsS_here : forall x xs, P x -> ExistsS P (scons x xs)
| ExistsS_there : forall x xs, ExistsS P xs -> ExistsS P (scons x xs).


(* Extracted target lemma. *)
Theorem ForallS_smap :
  forall (P Q : T -> Prop) (f : T -> T) s,
    (forall x, P x -> Q (f x)) ->
    ForallS P s ->
    ForallS Q (smap f s).
Proof.
  cofix CH.
  intros P Q f s Himp Hall.
  destruct Hall as [|x xs Hx Hall'].
  - rewrite smap_snil. constructor.
  - rewrite smap_scons. constructor.
    + apply Himp. exact Hx.
    + apply (CH P Q f xs Himp Hall').
Qed.

End CoqLoad_362a29d95842.
