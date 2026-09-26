(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_7_theories_Data_Tuple.v
   Target lemma: vector_extensionality_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d0a39589f903.
Require Import ExtLib.Data.Fin.

Fixpoint vector (T : Type) (n : nat) : Type :=
  match n with
  | O => unit
  | S n => T * vector T n
  end.

Fixpoint get {T} {n : nat} (f : fin n) : vector T n -> T :=
  match f in fin n return vector T n -> T with
  | F0 => fun v => fst v
  | FS f => fun v => get f (snd v)
  end.

Fixpoint put {T} {n : nat} (f : fin n) (t : T) : vector T n -> vector T n :=
  match f in fin n return vector T n -> vector T n with
  | F0 => fun v => (t, snd v)
  | FS f => fun v => (fst v, put f t (snd v))
  end.

Definition vector_hd {T : Type} {n : nat} (v : vector T (S n)) : T := fst v.

Definition vector_tl {T : Type} {n : nat} (v : vector T (S n)) : vector T n := snd v.

Lemma vector_extensionality :
  forall (T : Type) (n : nat) (v1 v2 : vector T n),
    (forall f : fin n, get f v1 = get f v2) ->
    v1 = v2.
Proof.
  induction n; intros v1 v2 H.
  - destruct v1.
    destruct v2.
    reflexivity.
  - destruct v1 as [x xs].
    destruct v2 as [y ys].
    assert (Hxy : x = y).
    {
      pose proof (H (@F0 n)) as H0.
      simpl in H0.
      exact H0.
    }
    assert (Hxs : xs = ys).
    {
      apply IHn.
      intro f.
      pose proof (H (@FS n f)) as Hf.
      simpl in Hf.
      exact Hf.
    }
    subst.
    reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma vector_extensionality_iff :
  forall (T : Type) (n : nat) (v1 v2 : vector T n),
    v1 = v2 <-> (forall f : fin n, get f v1 = get f v2).
Proof.
  intros T n v1 v2.
  split.
  - intros H f. subst. reflexivity.
  - intro H. apply vector_extensionality. exact H.
Qed.

End CoqLoad_d0a39589f903.
