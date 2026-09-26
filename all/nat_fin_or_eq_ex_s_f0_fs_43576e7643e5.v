(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_7_theories_Data_Tuple.v
   Target lemma: fin_case_S
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_43576e7643e5.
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
Lemma fin_case_S :
  forall (n : nat) (f : fin (S n)),
    f = F0 \/ exists g : fin n, f = FS g.
Proof.
  intros n f.
  exact (
    match f with
    | F0 => or_introl eq_refl
    | FS g => or_intror (ex_intro _ g eq_refl)
    end
  ).
Qed.

End CoqLoad_43576e7643e5.
