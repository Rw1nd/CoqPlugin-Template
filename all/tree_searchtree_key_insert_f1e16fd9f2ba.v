(* Source: extracted_lemmas-gpt/VFA/VFA_7_Extract.v
   Target lemma: SearchTree_insert
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f1e16fd9f2ba.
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

Lemma key_ltb_lt :
  forall x y : key, ltb x y = true <-> Z.lt x y.
Proof.
  intros x y.
  unfold ltb.
  apply Z.ltb_lt.
Qed.

Lemma key_ltb_ge :
  forall x y : key, ltb x y = false <-> Z.le y x.
Proof.
  intros x y.
  unfold ltb.
  apply Z.ltb_ge.
Qed.

Lemma ForallT_insert_lt :
  forall (V : Type) (t : tree V) (b x : key) (vx : V),
    ForallT (fun y (_ : V) => Z.lt y b) t ->
    Z.lt x b ->
    ForallT (fun y (_ : V) => Z.lt y b) (insert x vx t).
Proof.
  intros V t b x vx HFor Hx.
  induction HFor as [|l k v r Hk Hl IHl Hr IHr]; simpl.
  - constructor.
    + exact Hx.
    + constructor.
    + constructor.
  - destruct (ltb x k) eqn:Hxk.
    + constructor.
      * exact Hk.
      * apply IHl; exact Hx.
      * exact Hr.
    + destruct (ltb k x) eqn:Hkx.
      * constructor.
        -- exact Hk.
        -- exact Hl.
        -- apply IHr; exact Hx.
      * constructor.
        -- exact Hx.
        -- exact Hl.
        -- exact Hr.
Qed.

Lemma ForallT_insert_gt :
  forall (V : Type) (t : tree V) (b x : key) (vx : V),
    ForallT (fun y (_ : V) => Z.lt b y) t ->
    Z.lt b x ->
    ForallT (fun y (_ : V) => Z.lt b y) (insert x vx t).
Proof.
  intros V t b x vx HFor Hx.
  induction HFor as [|l k v r Hk Hl IHl Hr IHr]; simpl.
  - constructor.
    + exact Hx.
    + constructor.
    + constructor.
  - destruct (ltb x k) eqn:Hxk.
    + constructor.
      * exact Hk.
      * apply IHl; exact Hx.
      * exact Hr.
    + destruct (ltb k x) eqn:Hkx.
      * constructor.
        -- exact Hk.
        -- exact Hl.
        -- apply IHr; exact Hx.
      * constructor.
        -- exact Hx.
        -- exact Hl.
        -- exact Hr.
Qed.


(* Extracted target lemma. *)
Lemma SearchTree_insert :
  forall (V : Type) (x : key) (vx : V) (t : tree V),
    SearchTree t ->
    SearchTree (insert x vx t).
Proof.
  intros V x vx t Hst.
  induction Hst as [|l k v r Hstl IHl Hstr IHr Hlt Hgt]; simpl.
  - repeat constructor.
  - destruct (ltb x k) eqn:Hxk.
    + apply ST_T.
      * exact IHl.
      * exact Hstr.
      * apply ForallT_insert_lt.
        -- exact Hlt.
        -- apply key_ltb_lt in Hxk.
           exact Hxk.
      * exact Hgt.
    + destruct (ltb k x) eqn:Hkx.
      * apply ST_T.
        -- exact Hstl.
        -- exact IHr.
        -- exact Hlt.
        -- apply ForallT_insert_gt.
           ++ exact Hgt.
           ++ apply key_ltb_lt in Hkx.
              exact Hkx.
      * apply key_ltb_ge in Hxk.
        apply key_ltb_ge in Hkx.
        assert (x = k) by lia.
        subst x.
        apply ST_T; assumption.
Qed.

End CoqLoad_f1e16fd9f2ba.
