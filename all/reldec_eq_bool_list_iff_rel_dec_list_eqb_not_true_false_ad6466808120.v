(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_4_theories_Data_List.v
   Target lemma: list_eqb_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ad6466808120.
From Coq Require Import List EquivDec.

Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Structures.Monoid.

Require Import ExtLib.Structures.Reducible.

Require ExtLib.Data.Nat.

Require Import ExtLib.Tactics.Consider.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Structures.Traversable.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Structures.Applicative.

Export Coq.Lists.List.

From Coq Require Import Bool Lia Wf_nat.

Set Implicit Arguments.

Definition Monoid_list_app {T : Type} : Monoid (list T) :=
  {| monoid_plus := @app T; monoid_unit := @nil T |}.

Fixpoint allb {T : Type} (p : T -> bool) (ls : list T) : bool :=
  match ls with
  | nil => true
  | l :: ls => if p l then allb p ls else false
  end.

Inductive R_list_len {T : Type} : list T -> list T -> Prop :=
| R_l_len : forall n m, length n < length m -> R_list_len n m.

Fixpoint list_eqb {T : Type} {ED : RelDec (@eq T)} (ls rs : list T) : bool :=
  match ls, rs with
  | nil, nil => true
  | cons l ls, cons r rs => if rel_dec l r then list_eqb ls rs else false
  | _, _ => false
  end.

Fixpoint mapT_list
  {F : Type -> Type} {AF : Applicative F}
  {A B : Type} (f : A -> F B) (ls : list A) : F (list B) :=
  match ls with
  | nil => pure (@nil B)
  | l :: ls => ap (ap (pure (@cons B)) (f l)) (mapT_list f ls)
  end.

Fixpoint anyb {T : Type} (p : T -> bool) (ls : list T) : bool :=
  match ls with
  | nil => false
  | l :: ls => if p l then true else anyb p ls
  end.

Section AllbLemmas.

Context {T : Type}.

Variable p : T -> bool.

End AllbLemmas.

Section AnybLemmas.

Context {T : Type}.

Variable p : T -> bool.

End AnybLemmas.

Section RListLenLemmas.

Context {T : Type}.

End RListLenLemmas.

Section ListEqbLemmas.

Context {T : Type}.

Context {ED : RelDec (@eq T)}.

Hypothesis rel_dec_eq_true : forall x y : T, rel_dec x y = true <-> x = y.

Theorem list_eqb_refl :
    forall xs,
      list_eqb xs xs = true.
  Proof.
    induction xs as [| a xs IH]; simpl.
    - reflexivity.
    - rewrite (proj2 (rel_dec_eq_true a a) eq_refl).
      exact IH.
  Qed.

Theorem list_eqb_eq :
    forall xs ys,
      list_eqb xs ys = true <-> xs = ys.
  Proof.
    induction xs as [| a xs IH]; intros [| b ys]; simpl.
    - split; intros _; reflexivity.
    - split.
      + intros H. discriminate.
      + intros H. inversion H.
    - split.
      + intros H. discriminate.
      + intros H. inversion H.
    - destruct (rel_dec a b) eqn:Hab.
      + apply rel_dec_eq_true in Hab.
        subst b.
        rewrite IH.
        split.
        * intros H. subst. reflexivity.
        * intros H. inversion H. reflexivity.
      + split.
        * intros H. discriminate.
        * intros H. inversion H. subst.
          rewrite (proj2 (rel_dec_eq_true b b) eq_refl) in Hab.
          discriminate.
  Qed.


(* Extracted target lemma. *)
Theorem list_eqb_false_iff :
    forall xs ys,
      list_eqb xs ys = false <-> xs <> ys.
  Proof.
    intros xs ys.
    split.
    - intros H Heq.
      subst.
      rewrite list_eqb_refl in H.
      discriminate.
    - intros Hne.
      destruct (list_eqb xs ys) eqn:Heq.
      + exfalso.
        apply Hne.
        now apply (proj1 (list_eqb_eq xs ys)).
      + reflexivity.
  Qed.

End ListEqbLemmas.
End CoqLoad_ad6466808120.
