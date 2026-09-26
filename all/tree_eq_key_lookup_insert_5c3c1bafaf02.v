(* Source: extracted_lemmas-gpt/VFA/VFA_7_Extract.v
   Target lemma: lookup_insert_shadow
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5c3c1bafaf02.
From VFA Require Import Perm.

Require Extraction.

From Stdlib Require Import ZArith.

From Stdlib Require Import List Lia PeanoNat Sorting.Permutation.

Import ListNotations.

Definition int := Z.

Definition leb : int -> int -> bool := Z.leb.

Definition ltb : int -> int -> bool := Z.ltb.

Definition Abs : int -> int := Z.abs.

Definition key := int.

Inductive tree (V : Type) : Type :=
| E : tree V
| T : tree V -> key -> V -> tree V -> tree V.

Arguments E {V}.

Arguments T {V} _ _ _ _.

Definition empty_tree {V : Type} : tree V := E.

Fixpoint lookup {V : Type} (default : V) (x : key) (t : tree V) : V :=
  match t with
  | E => default
  | T l k v r =>
      if ltb x k
      then lookup default x l
      else if ltb k x then lookup default x r else v
  end.

Fixpoint elements_aux {V : Type} (t : tree V) (acc : list (key * V)) :
  list (key * V) :=
  match t with
  | E => acc
  | T l k v r => elements_aux l ((k, v) :: elements_aux r acc)
  end.

Definition elements {V : Type} (t : tree V) : list (key * V) :=
  elements_aux t [].

Fixpoint ins_int (i : int) (l : list int) :=
  match l with
  | [] => [i]
  | h :: t => if leb i h then i :: h :: t else h :: ins_int i t
  end.

Fixpoint insZ (i : Z) (l : list Z) :=
  match l with
  | [] => [i]
  | h :: t => if Z.leb i h then i :: h :: t else h :: insZ i t
  end.

Fixpoint ins (i : nat) (l : list nat) :=
  match l with
  | [] => [i]
  | h :: t => if i <=? h then i :: h :: t else h :: ins i t
  end.

Fixpoint sort_int (l : list int) : list int :=
  match l with
  | [] => []
  | h :: t => ins_int h (sort_int t)
  end.

Fixpoint sortZ (l : list Z) : list Z :=
  match l with
  | [] => []
  | h :: t => insZ h (sortZ t)
  end.

Fixpoint sort (l : list nat) : list nat :=
  match l with
  | [] => []
  | h :: t => ins h (sort t)
  end.

Inductive sorted : list int -> Prop :=
| sorted_nil : sorted []
| sorted_1 : forall x, sorted [x]
| sorted_cons :
    forall x y l, Z.le (Abs x) (Abs y) -> sorted (y :: l) -> sorted (x :: y :: l).

Fixpoint insert {V : Type} (x : key) (v : V) (t : tree V) : tree V :=
  match t with
  | E => T E x v E
  | T l y v' r =>
      if ltb x y
      then T (insert x v l) y v' r
      else if ltb y x then T l y v' (insert x v r) else T l x v r
  end.

Fixpoint size {V : Type} (t : tree V) : nat :=
  match t with
  | E => 0
  | T l _ _ r => S (size l + size r)
  end.

Inductive ForallT {V : Type} (P : key -> V -> Prop) : tree V -> Prop :=
| ForallT_E : ForallT P E
| ForallT_T :
    forall l k v r,
      P k v ->
      ForallT P l ->
      ForallT P r ->
      ForallT P (T l k v r).

Inductive SearchTree {V : Type} : tree V -> Prop :=
| ST_E : SearchTree E
| ST_T :
    forall l k v r,
      SearchTree l ->
      SearchTree r ->
      ForallT (fun x _ => Z.lt x k) l ->
      ForallT (fun x _ => Z.lt k x) r ->
      SearchTree (T l k v r).

Inductive sorted_kv {V : Type} : list (key * V) -> Prop :=
| sorted_kv_nil : sorted_kv []
| sorted_kv_1 : forall a, sorted_kv [a]
| sorted_kv_cons :
    forall a b l,
      Z.lt (fst a) (fst b) ->
      sorted_kv (b :: l) ->
      sorted_kv (a :: b :: l).

Definition all_lt {V : Type} (k : key) (l : list (key * V)) : Prop :=
  Forall (fun kv => Z.lt (fst kv) k) l.

Definition all_gt {V : Type} (k : key) (l : list (key * V)) : Prop :=
  Forall (fun kv => Z.lt k (fst kv)) l.

Inductive sorted_nat : list nat -> Prop :=
| sorted_nat_nil : sorted_nat []
| sorted_nat_1 : forall x, sorted_nat [x]
| sorted_nat_cons :
    forall x y l, x <= y -> sorted_nat (y :: l) -> sorted_nat (x :: y :: l).

Inductive sorted_Z : list Z -> Prop :=
| sorted_Z_nil : sorted_Z []
| sorted_Z_1 : forall x, sorted_Z [x]
| sorted_Z_cons :
    forall x y l, Z.le x y -> sorted_Z (y :: l) -> sorted_Z (x :: y :: l).

Inductive sorted_int_le : list int -> Prop :=
| sorted_int_le_nil : sorted_int_le []
| sorted_int_le_1 : forall x, sorted_int_le [x]
| sorted_int_le_cons :
    forall x y l, Z.le x y -> sorted_int_le (y :: l) -> sorted_int_le (x :: y :: l).

Lemma key_ltb_ge :
  forall x y : key, ltb x y = false <-> Z.le y x.
Proof.
  intros x y.
  unfold ltb.
  apply Z.ltb_ge.
Qed.

Lemma key_ltb_false_false_eq :
  forall x y : key, ltb x y = false -> ltb y x = false -> x = y.
Proof.
  intros x y Hxy Hyx.
  apply key_ltb_ge in Hxy.
  apply key_ltb_ge in Hyx.
  lia.
Qed.

Lemma lookup_insert_eq :
  forall (V : Type) (default : V) (x : key) (v : V) (t : tree V),
    lookup default x (insert x v t) = v.
Proof.
  intros V default x v t.
  unfold ltb.
  induction t as [|l IHl y v' r IHr]; simpl.
  - unfold ltb.
    destruct (Z.ltb x x) eqn:Hxy.
    + exfalso.
      pose proof (Z.ltb_irrefl x) as Hfalse.
      rewrite Hfalse in Hxy.
      discriminate.
    + reflexivity.
  - destruct (ltb x y) eqn:Hxy.
    + simpl.
      rewrite Hxy.
      exact IHl.
    + destruct (ltb y x) eqn:Hyx.
      * simpl.
        rewrite Hxy, Hyx.
        exact IHr.
      * simpl.
        destruct (ltb x x) eqn:Hxx; simpl.
        try (
          exfalso;
          unfold ltb in Hxx;
          pose proof (Z.ltb_irrefl x) as Hfalse;
          rewrite Hfalse in Hxx;
          discriminate
        ).
        reflexivity.
Qed.

Lemma lookup_insert_neq :
  forall (V : Type) (default : V) (x y : key) (v : V) (t : tree V),
    x <> y ->
    lookup default y (insert x v t) = lookup default y t.
Proof.
  intros V default x y v t Hneq.
  induction t as [|l IHl k v' r IHr]; simpl.
  - destruct (ltb y x) eqn:Hyx.
    + reflexivity.
    + destruct (ltb x y) eqn:Hxy.
      * reflexivity.
      * exfalso.
        apply Hneq.
        apply key_ltb_false_false_eq; assumption.
  - destruct (ltb x k) eqn:Hxk.
    + simpl.
      destruct (ltb y k) eqn:Hyk.
      * apply IHl; exact Hneq.
      * destruct (ltb k y) eqn:Hky.
        -- reflexivity.
        -- reflexivity.
    + destruct (ltb k x) eqn:Hkx.
      * simpl.
        destruct (ltb y k) eqn:Hyk.
        -- reflexivity.
        -- destruct (ltb k y) eqn:Hky.
           ++ apply IHr; exact Hneq.
           ++ reflexivity.
      * simpl.
        destruct (ltb y k) eqn:Hyk.
        -- assert (x = k) as Hx_eq_k.
           { apply key_ltb_false_false_eq; [exact Hxk | exact Hkx]. }
           subst x.
           rewrite Hyk.
           reflexivity.
        -- destruct (ltb k y) eqn:Hky.
           ++ assert (x = k) as Hx_eq_k.
              { apply key_ltb_false_false_eq; [exact Hxk | exact Hkx]. }
              subst x.
              rewrite Hyk.
              rewrite Hky.
              reflexivity.
           ++ exfalso.
              apply key_ltb_ge in Hxk.
              apply key_ltb_ge in Hkx.
              apply key_ltb_ge in Hyk.
              apply key_ltb_ge in Hky.
              apply Hneq.
              lia.
Qed.


(* Extracted target lemma. *)
Lemma lookup_insert_shadow :
  forall (V : Type) (default : V) (x y : key) (v1 v2 : V) (t : tree V),
    lookup default y (insert x v2 (insert x v1 t)) =
    lookup default y (insert x v2 t).
Proof.
  intros V default x y v1 v2 t.
  destruct (Z.eq_dec y x) as [Heq|Hneq].
  - subst y.
    rewrite lookup_insert_eq.
    rewrite lookup_insert_eq.
    reflexivity.
  - assert (x <> y) as Hxny.
      { intro Heq; apply Hneq; symmetry; exact Heq. }
    assert (lookup default y (insert x v2 (insert x v1 t)) = lookup default y t) as Hl.
    { rewrite lookup_insert_neq by exact Hxny.
      rewrite lookup_insert_neq by exact Hxny.
      reflexivity. }
    assert (lookup default y (insert x v2 t) = lookup default y t) as Hr.
    { rewrite lookup_insert_neq by exact Hxny.
      reflexivity. }
    rewrite Hl, Hr.
    reflexivity.
Qed.

End CoqLoad_5c3c1bafaf02.
