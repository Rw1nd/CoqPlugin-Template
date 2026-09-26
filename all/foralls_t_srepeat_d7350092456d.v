(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_41_theories_Data_Stream.v
   Target lemma: ForallS_srepeat
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d7350092456d.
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

CoFixpoint srepeat (x : T) : stream :=
  scons x (srepeat x).

Lemma srepeat_unfold :
  forall x, srepeat x = scons x (srepeat x).
Proof.
  intro x.
  apply shd_stl_reconstruct with (s := srepeat x) (x := x) (xs := srepeat x).
  - unfold shd.
    unfold srepeat.
    simpl. reflexivity.
  - unfold stl.
    unfold srepeat.
    simpl. reflexivity.
Qed.

CoInductive ForallS (P : T -> Prop) : stream -> Prop :=
| ForallS_snil : ForallS P snil
| ForallS_scons : forall x xs, P x -> ForallS P xs -> ForallS P (scons x xs).

Inductive ExistsS (P : T -> Prop) : stream -> Prop :=
| ExistsS_here : forall x xs, P x -> ExistsS P (scons x xs)
| ExistsS_there : forall x xs, ExistsS P xs -> ExistsS P (scons x xs).


(* Extracted target lemma. *)
Theorem ForallS_srepeat :
  forall (P : T -> Prop) x,
    P x ->
    ForallS P (srepeat x).
Proof.
  cofix CH.
  intros P x Hx.
  rewrite srepeat_unfold.
  constructor.
  - exact Hx.
  - apply CH. exact Hx.
Qed.

End CoqLoad_d7350092456d.
