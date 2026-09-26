(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: lookup_remove_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_86d29329a576.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export AuxLib.

From Coq Require Import Lists.List.

Import ListNotations.

Parameter A : Type.

Parameter B : Type.

Inductive unique_key : list (A * B) -> Prop :=
  | unique_key_nil : unique_key []
  | unique_key_cons :
      forall (a : A) (b : B) l,
      (forall b : B, ~ In (a, b) l) ->
      unique_key l -> unique_key ((a, b) :: l).

Definition key_in (a : A) (l : list (A * B)) : Prop :=
  exists b : B, In (a, b) l.

Definition disjoint_keys (l1 l2 : list (A * B)) : Prop :=
  forall a b1 b2, In (a, b1) l1 -> In (a, b2) l2 -> False.

Parameter eq_dec : forall x y : A, {x = y} + {x <> y}.

Fixpoint lookup (a : A) (l : list (A * B)) : option B :=
  match l with
  | [] => None
  | (a', b) :: t => if eq_dec a a' then Some b else lookup a t
  end.

Fixpoint remove_key (a : A) (l : list (A * B)) : list (A * B) :=
  match l with
  | [] => []
  | (a', b) :: t =>
      if eq_dec a a' then remove_key a t else (a', b) :: remove_key a t
  end.

Definition update (a : A) (b : B) (l : list (A * B)) : list (A * B) :=
  (a, b) :: remove_key a l.


(* Extracted target lemma. *)
Lemma lookup_remove_neq :
  forall a a' l,
    a' <> a ->
    lookup a' (remove_key a l) = lookup a' l.
Proof.
  intros a a' l Hneq.
  induction l as [| [k v] t IH]; simpl.
  - reflexivity.
  - destruct (eq_dec a k) as [E | E].
    + subst k.
      simpl.
      destruct (eq_dec a' a) as [E' | E'].
      * contradiction.
      * exact IH.
    + simpl.
      destruct (eq_dec a' k) as [E' | E'].
      * reflexivity.
      * exact IH.
Qed.

End CoqLoad_86d29329a576.
