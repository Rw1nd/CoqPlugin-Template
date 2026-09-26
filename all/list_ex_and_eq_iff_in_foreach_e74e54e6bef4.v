(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_24_theories_Programming_Extras.v
   Target lemma: In_forEach_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e74e54e6bef4.
Require Import List.

Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Core.RelDec.

Import MonadNotation ListNotations.

Definition forEach {A} {B} (xs : list A) (f : A -> B) : list B := map f xs.

Definition lsingleton {A} (x : A) : list A := [x].

Definition secondf {A} {B} {C} (f : B -> C) (xy : A * B) : A * C :=
  let (x, y) := xy in (x, f y).

Definition firstf {A} {B} {C} (f : A -> C) (xy : A * B) : C * B :=
  let (x, y) := xy in (f x, y).

Definition deprecated_uncurry {A} {B} {C} (f : A -> B -> C) (x : A * B) : C :=
  let (a, b) := x in f a b.

Definition deprecated_curry {A} {B} {C} (f : A * B -> C) (a : A) (b : B) : C :=
  f (a, b).

Fixpoint update {K} {V} {kRealDec : RelDec (@eq K)} x v l : list (K * V) :=
  match l with
  | [] => [(x, v)]
  | (y, w) :: l' =>
      if eq_dec x y then (x, v) :: l' else (y, w) :: update x v l'
  end.

Definition updateMany {K} {V} {kRealDec : RelDec (@eq K)}
  (ups : list (K * V)) (init : list (K * V)) : list (K * V) :=
  fold_right (fun (kv : K * V) (acc : list (K * V)) =>
    let (x, v) := kv in
    update x v acc) init ups.

Definition sum_tot {A} (x : A + A) : A :=
  match x with
  | inl a => a
  | inr a => a
  end.

Fixpoint deprecated_zip {A} {B} (xs : list A) (ys : list B) : list (A * B) :=
  match xs, ys with
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x, y) :: deprecated_zip xs ys
  end.

Fixpoint deprecated_unzip {A} {B} (xys : list (A * B)) : list A * list B :=
  match xys with
  | [] => ([], [])
  | (x, y) :: xys =>
      let (xs, ys) := deprecated_unzip xys in (x :: xs, y :: ys)
  end.

Notation unzip := deprecated_unzip.

Fixpoint lookup {K} {V} {kRealDec : RelDec (@eq K)}
  (x : K) (l : list (K * V)) : option V :=
  match l with
  | [] => None
  | (y, w) :: l' => if eq_dec x y then Some w else lookup x l'
  end.

Definition keys {K} {V} (l : list (K * V)) : list K := map fst l.


(* Extracted target lemma. *)
Lemma In_forEach_iff {A B} (f : A -> B) (xs : list A) (y : B) :
  In y (forEach xs f) <-> exists x, In x xs /\ y = f x.
Proof.
  split; intro H.
  - apply in_map_iff in H.
    destruct H as [x [Hx1 Hx2]].
    exists x.
    split.
    + exact Hx2.
    + symmetry. exact Hx1.
  - destruct H as [x [Hx1 Hx2]].
    subst y.
    apply in_map.
    exact Hx1.
Qed.

End CoqLoad_e74e54e6bef4.
