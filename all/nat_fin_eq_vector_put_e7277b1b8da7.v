(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_7_theories_Data_Tuple.v
   Target lemma: put_same_injective
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e7277b1b8da7.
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
Lemma put_same_injective :
  forall (T : Type) (n : nat) (f : fin n) (t u : T) (v : vector T n),
    put f t v = put f u v ->
    t = u.
Proof.
  intros T n f t u v H.
  assert (H0 : get f (put f t v) = get f (put f u v)).
  {
    rewrite H.
    reflexivity.
  }
  repeat rewrite get_put_eq in H0.
  exact H0.
Qed.

End CoqLoad_e7277b1b8da7.
