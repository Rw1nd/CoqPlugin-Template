(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_24_theories_Programming_Extras.v
   Target lemma: deprecated_zip_nth_error
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ad67d393dfdb.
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
Lemma deprecated_zip_nth_error {A B}
      (xs : list A) (ys : list B) (n : nat) (a : A) (b : B) :
  nth_error xs n = Some a ->
  nth_error ys n = Some b ->
  nth_error (deprecated_zip xs ys) n = Some (a, b).
Proof.
  revert xs ys a b.
  induction n as [|n IH]; intros xs ys a b Hx Hy.
  - destruct xs as [|x xs]; simpl in Hx; try discriminate.
    destruct ys as [|y ys]; simpl in Hy; try discriminate.
    inversion Hx; inversion Hy; subst.
    reflexivity.
  - destruct xs as [|x xs]; simpl in Hx.
    + discriminate.
    + destruct ys as [|y ys]; simpl in Hy.
      * discriminate.
      * simpl.
        apply IH; assumption.
Qed.

End CoqLoad_ad67d393dfdb.
