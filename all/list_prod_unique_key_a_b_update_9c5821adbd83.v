(* Source: extracted_lemmas-gpt/Huffman/Huffman_13_theories_UniqueKey.v
   Target lemma: unique_key_update
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9c5821adbd83.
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

Lemma remove_key_absent :
  forall a l b,
    ~ In (a, b) (remove_key a l).
Proof.
  intros a l.
  induction l as [| [k v] t IH]; simpl; intros b HIn.
  - inversion HIn.
  - destruct (eq_dec a k) as [E | E].
    + apply (IH b).
      exact HIn.
    + destruct HIn as [HIn | HIn].
      * inversion HIn; subst.
        apply E.
        reflexivity.
      * apply (IH b).
        exact HIn.
Qed.

Lemma unique_key_remove_key :
  forall a l,
    unique_key l ->
    unique_key (remove_key a l).
Proof.
  intros a l Huniq.
  induction Huniq as [| k v t Hfresh Huniq IH]; simpl.
  - constructor.
  - destruct (eq_dec a k) as [E | E].
    + exact IH.
    + constructor.
      * intros b HIn.
        apply (Hfresh b).
        apply In_remove_key in HIn.
        exact HIn.
      * exact IH.
Qed.


(* Extracted target lemma. *)
Lemma unique_key_update :
  forall a b l,
    unique_key l ->
    unique_key (update a b l).
Proof.
  intros a b l Huniq.
  unfold update.
  constructor.
  - intros b' HIn.
    eapply remove_key_absent.
    exact HIn.
  - apply unique_key_remove_key.
    exact Huniq.
Qed.

End CoqLoad_9c5821adbd83.
