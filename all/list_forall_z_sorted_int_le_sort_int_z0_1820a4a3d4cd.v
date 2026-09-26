(* Source: extracted_lemmas-gpt/VFA/VFA_7_Extract.v
   Target lemma: sort_int_sorted_nonneg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1820a4a3d4cd.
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

Lemma int_leb_le :
  forall x y : int, leb x y = true <-> Z.le x y.
Proof.
  intros x y.
  unfold leb.
  apply Z.leb_le.
Qed.

Lemma int_leb_gt :
  forall x y : int, leb x y = false <-> Z.lt y x.
Proof.
  intros x y.
  unfold leb.
  apply Z.leb_gt.
Qed.

Lemma ins_sorted_int_le :
  forall i l, sorted_int_le l -> sorted_int_le (ins_int i l).
Proof.
  intros i l Hs.
  induction Hs as [|x|x y l Hxy Htail IH]; simpl.
  - constructor.
  - destruct (leb i x) eqn:Hix.
    + apply int_leb_le in Hix.
      apply sorted_int_le_cons.
      * exact Hix.
      * constructor.
    + apply int_leb_gt in Hix.
      apply sorted_int_le_cons.
      * lia.
      * constructor.
  - destruct (leb i x) eqn:Hix.
    + apply int_leb_le in Hix.
      apply sorted_int_le_cons.
      * exact Hix.
      * apply sorted_int_le_cons; assumption.
    + apply int_leb_gt in Hix.
      destruct (leb i y) eqn:Hiy.
      * apply int_leb_le in Hiy.
        apply sorted_int_le_cons.
        -- lia.
        -- apply sorted_int_le_cons.
           ++ exact Hiy.
           ++ exact Htail.
      * simpl in IH.
        rewrite Hiy in IH.
        apply sorted_int_le_cons.
        -- exact Hxy.
        -- exact IH.
Qed.

Lemma sort_sorted_int_le :
  forall l, sorted_int_le (sort_int l).
Proof.
  induction l as [|h t IH]; simpl.
  - constructor.
  - apply ins_sorted_int_le.
    exact IH.
Qed.

Lemma ins_int_preserves_nonneg :
  forall i l,
    Forall (fun x : int => Z.le 0 x) l ->
    Z.le 0 i ->
    Forall (fun x : int => Z.le 0 x) (ins_int i l).
Proof.
  intros i l Hfor Hni.
  induction l as [|h t IH]; simpl in *.
  - constructor.
    + exact Hni.
    + constructor.
  - inversion Hfor; subst.
    destruct (leb i h) eqn:Hih.
    + constructor.
      * exact Hni.
      * constructor.
        -- assumption.
        -- assumption.
    + constructor.
      * assumption.
      * apply IH.
        -- assumption.
Qed.

Lemma sort_int_preserves_nonneg :
  forall l,
    Forall (fun x : int => Z.le 0 x) l ->
    Forall (fun x : int => Z.le 0 x) (sort_int l).
Proof.
  intros l Hfor.
  induction l as [|h t IH]; simpl in *.
  - constructor.
  - inversion Hfor; subst.
    apply ins_int_preserves_nonneg.
    + apply IH.
      assumption.
    + assumption.
Qed.

Lemma sorted_int_le_to_abs_sorted :
  forall l,
    Forall (fun x : int => Z.le 0 x) l ->
    sorted_int_le l ->
    sorted l.
Proof.
  intros l Hnon Hs.
  revert Hnon.
  induction Hs as [|x|x y l Hxy Htail IH]; intros Hnon.
  - constructor.
  - constructor.
  - inversion Hnon as [|x' l' Hx Hrest]; subst.
    pose proof Hrest as Hrest0.
    inversion Hrest0 as [|y' l'' Hy _]; subst.
    apply sorted_cons.
    + rewrite Z.abs_eq by exact Hx.
      rewrite Z.abs_eq by exact Hy.
      lia.
    + apply IH.
      exact Hrest.
Qed.


(* Extracted target lemma. *)
Lemma sort_int_sorted_nonneg :
  forall l,
    Forall (fun x : int => Z.le 0 x) l ->
    sorted (sort_int l).
Proof.
  intros l Hnon.
  apply sorted_int_le_to_abs_sorted.
  - apply sort_int_preserves_nonneg.
    exact Hnon.
  - apply sort_sorted_int_le.
Qed.

End CoqLoad_1820a4a3d4cd.
