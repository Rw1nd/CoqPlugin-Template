(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_46_theories_Data_Vector.v
   Target lemma: vector_cons_inj
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cc554c8106f5.
Require Import ExtLib.Data.Fin.

Require Import Coq.Program.Equality.

Set Implicit Arguments.

Inductive vector (T : Type) : nat -> Type :=
| Vnil : vector T O
| Vcons : forall {n}, T -> vector T n -> vector T (S n).

Arguments vector T _.

Arguments Vnil {T}.

Arguments Vcons {T n} _ _.

Definition vector_hd {T} n (v : vector T (S n)) : T :=
  match v in vector _ n' return match n' with
                                | O => unit
                                | S _ => T
                                end
  with
  | Vnil => tt
  | Vcons x _ => x
  end.

Arguments vector_hd {T n} v.

Definition vector_tl {T} n (v : vector T (S n)) : vector T n :=
  match v in vector _ n' return match n' with
                                | O => unit
                                | S n0 => vector T n0
                                end
  with
  | Vnil => tt
  | Vcons _ xs => xs
  end.

Arguments vector_tl {T n} v.

Fixpoint get {T} {n : nat} (f : fin n) : vector T n -> T :=
  match f in fin n return vector T n -> T with
  | F0 => @vector_hd T _
  | FS f' => fun v => get f' (vector_tl v)
  end.

Arguments get {T n} f v.

Fixpoint put {T} {n : nat} (f : fin n) (t : T) : vector T n -> vector T n :=
  match f in fin n return vector T n -> vector T n with
  | F0 => fun v => Vcons t (vector_tl v)
  | FS f' => fun v => Vcons (vector_hd v) (put f' t (vector_tl v))
  end.

Arguments put {T n} f t v.

Inductive ForallV {T} (P : T -> Prop) : forall n, vector T n -> Prop :=
| ForallV_nil : ForallV P Vnil
| ForallV_cons : forall n e es, P e -> @ForallV T P n es -> ForallV P (Vcons e es).

Arguments ForallV_nil {T P}.

Arguments ForallV_cons {T P n e es} _ _.

Fixpoint vector_map {T U} (f : T -> U) {n} (v : vector T n) : vector U n :=
  match v with
  | Vnil => Vnil
  | Vcons x xs => Vcons (f x) (vector_map f xs)
  end.

Arguments vector_map {T U} f {n} v.

Lemma ForallV_vector_tl {T} (P : T -> Prop) n (v : vector T (S n))
  (pf : ForallV P v) : ForallV P (vector_tl v).
Admitted.

Arguments ForallV_vector_tl {T} P {n} v pf.

Lemma ForallV_vector_hd {T} (P : T -> Prop) n (v : vector T (S n))
  (pf : ForallV P v) : P (vector_hd v).
Admitted.

Arguments ForallV_vector_hd {T} P {n} v pf.

Inductive vector_In {T} (a : T) : forall {n}, vector T n -> Prop :=
| vHere : forall n rst, @vector_In T a (S n) (Vcons a rst)
| vNext : forall n rst b, @vector_In T a n rst -> @vector_In T a (S n) (Vcons b rst).

Arguments vHere {T a n rst}.

Arguments vNext {T a n rst b} _.

Lemma vector_hd_cons {T} :
  forall n (x : T) (xs : vector T n),
    vector_hd (Vcons x xs) = x.
Proof.
  intros n x xs.
  reflexivity.
Qed.

Lemma vector_tl_cons {T} :
  forall n (x : T) (xs : vector T n),
    vector_tl (Vcons x xs) = xs.
Proof.
  intros n x xs.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma vector_cons_inj {T} :
  forall n (x y : T) (xs ys : vector T n),
    Vcons x xs = Vcons y ys ->
    x = y /\ xs = ys.
Proof.
  intros n x y xs ys H.
  split.
  - (* Inject head via vector_hd *)
    assert (vector_hd (Vcons x xs) = vector_hd (Vcons y ys)) as Hhd by
        exact (f_equal (fun v => @vector_hd T n v) H).
    rewrite !vector_hd_cons in Hhd.
    exact Hhd.
  - (* Inject tail via vector_tl *)
    assert (vector_tl (Vcons x xs) = vector_tl (Vcons y ys)) as Htl by
        exact (f_equal (fun v => @vector_tl T n v) H).
    rewrite !vector_tl_cons in Htl.
    exact Htl.
Qed.

End CoqLoad_cc554c8106f5.
