(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: lookup_none_key_in
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_96fa1d3168de.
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

Lemma lookup_none_iff :
  forall a l,
    lookup a l = None <-> forall b, ~ In (a, b) l.
Proof.
  intros a l.
  induction l as [| [k v] t IH]; simpl.
  - split.
    + intros _ b HIn.
      inversion HIn.
    + intros _.
      reflexivity.
  - destruct (eq_dec a k) as [E | E].
    + subst k.
      split.
      * intros H b HIn.
        inversion H.
      * intros H.
        exfalso.
        apply (H v).
        left.
        reflexivity.
    + split.
      * intros H b HIn.
        destruct HIn as [HIn | HIn].
        -- inversion HIn; subst.
           contradiction.
        -- pose proof (proj1 IH H) as Hnone.
           apply (Hnone b).
           exact HIn.
      * intros H.
        apply (proj2 IH).
        intros b HIn.
        apply (H b).
        right.
        exact HIn.
Qed.


(* Extracted target lemma. *)
Lemma lookup_none_key_in :
  forall a l,
    lookup a l = None <-> ~ key_in a l.
Proof.
  intros a l.
  split.
  - intros H [b Hin].
    pose proof (proj1 (lookup_none_iff a l) H b) as Hnot.
    apply Hnot.
    exact Hin.
  - intros H.
    apply (proj2 (lookup_none_iff a l)).
    intros b Hin.
    apply H.
    exists b.
    exact Hin.
Qed.

End CoqLoad_96fa1d3168de.
