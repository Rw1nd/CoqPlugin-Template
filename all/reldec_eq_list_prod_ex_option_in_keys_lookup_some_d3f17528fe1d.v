(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_24_theories_Programming_Extras.v
   Target lemma: in_keys_lookup_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d3f17528fe1d.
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

Lemma lookup_cons_eq {K V} {kRealDec : RelDec (@eq K)}
      (x y : K) (w : V) (l : list (K * V)) :
  x = y ->
  lookup x ((y, w) :: l) = Some w.
Admitted.


(* Extracted target lemma. *)
Lemma in_keys_lookup_some {K V} {kRealDec : RelDec (@eq K)}
      (x : K) (l : list (K * V)) :
  In x (keys l) -> exists v, lookup x l = Some v.
Proof.
  induction l as [|[y w] l IH]; simpl; intro Hin.
  - contradiction.
  - simpl in Hin.
    destruct Hin as [Hxy | HinTail].
    + (* x = y, so the head contributes w *)
      exists w.
      apply lookup_cons_eq.
      symmetry. exact Hxy.
    + (* x occurs in the tail, so we get a witness from IH *)
      destruct (IH HinTail) as [v Hv].
      destruct (eq_dec x y) eqn:Heq.
      * (* eq_dec x y = true => lookup returns Some w *)
        exists w.
        simpl. reflexivity.
      * (* eq_dec x y = false => lookup follows the tail *)
        exists v.
        simpl. exact Hv.
Qed.

End CoqLoad_d3f17528fe1d.
