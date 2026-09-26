(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: key_in_remove_key_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_64d8ce13a7ef.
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

Lemma In_remove_key :
  forall a a' b l,
    In (a', b) (remove_key a l) ->
    In (a', b) l.
Proof.
  intros a a' b l.
  induction l as [| [k v] t IH]; simpl; intro HIn.
  - inversion HIn.
  - destruct (eq_dec a k) as [E | E].
    + right.
      apply IH.
      exact HIn.
    + destruct HIn as [HIn | HIn].
      * left.
        exact HIn.
      * right.
        apply IH.
        exact HIn.
Qed.

Lemma In_remove_key_neq :
  forall a a' b l,
    In (a', b) (remove_key a l) ->
    a' <> a.
Proof.
  intros a a' b l.
  induction l as [| [k v] t IH]; simpl; intro HIn.
  - inversion HIn.
  - destruct (eq_dec a k) as [E | E].
    + apply IH.
      exact HIn.
    + destruct HIn as [HIn | HIn].
      * intro Heq.
        inversion HIn; subst.
        apply E.
        symmetry.
        reflexivity.
      * apply IH.
        exact HIn.
Qed.

Lemma In_remove_key_preserve :
  forall a a' b l,
    a' <> a ->
    In (a', b) l ->
    In (a', b) (remove_key a l).
Proof.
  intros a a' b l Hneq HIn.
  induction l as [| [k v] t IH]; simpl in *.
  - inversion HIn.
  - destruct HIn as [HIn | HIn].
    + inversion HIn; subst.
      destruct (eq_dec a a') as [E | E].
      * exfalso.
        apply Hneq.
        symmetry.
        exact E.
      * left.
        reflexivity.
    + destruct (eq_dec a k) as [E | E].
      * apply IH.
        exact HIn.
      * right.
        apply IH.
        exact HIn.
Qed.


(* Extracted target lemma. *)
Lemma key_in_remove_key_iff :
  forall a a' l,
    key_in a' (remove_key a l) <-> a' <> a /\ key_in a' l.
Proof.
  intros a a' l.
  split.
  - intros [b Hin].
    split.
    + eapply In_remove_key_neq.
      exact Hin.
    + exists b.
      eapply In_remove_key.
      exact Hin.
  - intros [Hneq [b Hin]].
    exists b.
    eapply In_remove_key_preserve.
    + exact Hneq.
    + exact Hin.
Qed.

End CoqLoad_64d8ce13a7ef.
