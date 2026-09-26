(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: ForallS_sapp
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_70992fcb5d3b.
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

CoFixpoint smap (f : T -> T) (s : stream) : stream :=
  match s with
  | snil => snil
  | scons x xs => scons (f x) (smap f xs)
  end.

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

CoFixpoint srepeat (x : T) : stream :=
  scons x (srepeat x).

CoInductive ForallS (P : T -> Prop) : stream -> Prop :=
| ForallS_snil : ForallS P snil
| ForallS_scons : forall x xs, P x -> ForallS P xs -> ForallS P (scons x xs).

Inductive ExistsS (P : T -> Prop) : stream -> Prop :=
| ExistsS_here : forall x xs, P x -> ExistsS P (scons x xs)
| ExistsS_there : forall x xs, ExistsS P xs -> ExistsS P (scons x xs).


(* Extracted target lemma. *)
Theorem ForallS_sapp :
  forall (P : T -> Prop) s1 s2,
    ForallS P s1 ->
    ForallS P s2 ->
    ForallS P (sapp s1 s2).
Proof.
  cofix CH.
  intros P s1 s2 H1 H2.
  destruct H1 as [|x xs Hx H1'].
  - rewrite (sapp_snil_l s2). exact H2.
  - rewrite (sapp_scons x xs s2). constructor.
    + exact Hx.
    + apply (CH P xs s2 H1' H2).
Qed.

End CoqLoad_70992fcb5d3b.
