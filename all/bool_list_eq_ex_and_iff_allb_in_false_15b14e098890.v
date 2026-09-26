(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_4_theories_Data_List.v
   Target lemma: allb_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_15b14e098890.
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

Theorem allb_true_iff :
    forall ls,
      allb p ls = true <-> forall x, In x ls -> p x = true.
  Proof.
    induction ls as [| a ls IH]; simpl.
    - split.
      + intros _. intros x HIn. inversion HIn.
      + intros _. reflexivity.
    - destruct (p a) eqn:Ha.
      + split.
        * intros H x [Hx | HIn].
          { subst. exact Ha. }
          { exact (((proj1 IH) H) x HIn). }
        * intros H.
          apply (proj2 IH).
          intros x HIn.
          apply H.
          right.
          exact HIn.
      + split.
        * intros H. discriminate.
        * intros H.
          specialize (H a (or_introl eq_refl)).
          rewrite Ha in H.
          discriminate.
  Qed.

Theorem allb_false_exists :
    forall ls,
      allb p ls = false ->
      exists x, In x ls /\ p x = false.
  Proof.
    induction ls as [| a ls IH]; simpl.
    - intros H. discriminate.
    - destruct (p a) eqn:Ha.
      + intros H.
        apply IH in H.
        destruct H as [x [HIn Hx]].
        exists x.
        split.
        * right. exact HIn.
        * exact Hx.
      + intros _.
        exists a.
        split.
        * left. reflexivity.
        * exact Ha.
  Qed.


(* Extracted target lemma. *)
Theorem allb_false_iff :
    forall ls,
      allb p ls = false <-> exists x, In x ls /\ p x = false.
  Proof.
    intros ls.
    split.
    - apply allb_false_exists.
    - intros [x [HIn Hx]].
      destruct (allb p ls) eqn:HAll.
      + exfalso.
        pose proof ((proj1 (allb_true_iff ls)) HAll x HIn) as Hpx.
        rewrite Hx in Hpx.
        discriminate.
      + reflexivity.
  Qed.

End AllbLemmas.
End CoqLoad_15b14e098890.
