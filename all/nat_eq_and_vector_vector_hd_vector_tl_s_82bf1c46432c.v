(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_7_theories_Data_Tuple.v
   Target lemma: vector_eq_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_82bf1c46432c.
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


(* Extracted target lemma. *)
Lemma vector_eq_elim :
  forall (T : Type) (n : nat) (v1 v2 : vector T (S n)),
    v1 = v2 ->
    vector_hd v1 = vector_hd v2 /\ vector_tl v1 = vector_tl v2.
Proof.
  intros T n v1 v2 H.
  subst.
  split; reflexivity.
Qed.

End CoqLoad_82bf1c46432c.
