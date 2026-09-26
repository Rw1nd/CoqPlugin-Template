(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_7_theories_Data_Tuple.v
   Target lemma: put_fixed_point_value
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fef04dcfe073.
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

Lemma get_put_eq :
  forall (T : Type) (n : nat) (f : fin n) (t : T) (v : vector T n),
    get f (put f t v) = t.
Proof.
  induction f; intros t v.
  - destruct v as [x xs].
    simpl.
    reflexivity.
  - destruct v as [x xs].
    simpl.
    apply IHf.
Qed.


(* Extracted target lemma. *)
Lemma put_fixed_point_value :
  forall (T : Type) (n : nat) (f : fin n) (t : T) (v : vector T n),
    put f t v = v ->
    get f v = t.
Proof.
  intros T n f t v H.
  assert (H0 : get f (put f t v) = get f v).
  {
    rewrite H.
    reflexivity.
  }
  rewrite get_put_eq in H0.
  symmetry.
  exact H0.
Qed.

End CoqLoad_fef04dcfe073.
