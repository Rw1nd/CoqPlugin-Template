(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_73_theories_Structures_Foldable.v
   Target lemma: fold_eq_all
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_664923f5a2dd.
Require Import Coq.Lists.List.

Require Import ExtLib.Structures.Monoid.

Section FoldableFacts.

Context {A T : Type}.

Variable Add : A -> T -> T -> Prop.

Class Foldable : Type := {
  fold_mon : forall m {M : Monoid m}, (A -> m) -> T -> m
}.

Context {Foldable_T : Foldable}.

Definition EndoMonoid (R : Type) : Monoid (R -> R) :=
  {| monoid_plus := fun g h x => g (h x);
     monoid_unit := fun x => x |}.

Definition ListMonoid : Monoid (list A) :=
  {| monoid_plus := @List.app A;
     monoid_unit := @nil A |}.

Definition fold (R : Type) (f : A -> R -> R) (init : R) (s : T) : R :=
  @fold_mon Foldable_T (R -> R) (EndoMonoid R) f s init.

Definition toList : T -> list A :=
  @fold_mon Foldable_T (list A) ListMonoid (fun x => x :: nil).

Class FoldableOk : Type := {
  fold_ind :
    forall m (M : Monoid m) (ML : MonoidLaws M)
           (P : m -> Prop) (f : A -> m) (u : T),
      P (monoid_unit M) ->
      (forall x y z,
         Add x y z ->
         P (@fold_mon Foldable_T m M f y) ->
         P (monoid_plus M (f x) (@fold_mon Foldable_T m M f z))) ->
      P (@fold_mon Foldable_T m M f u)
}.


(* Extracted target lemma. *)
Lemma fold_eq_all :
  forall (R : Type) (f g : A -> R -> R) (init init' : R) (s t : T),
    f = g ->
    init = init' ->
    s = t ->
    fold R f init s = fold R g init' t.
Proof.
  intros R f g init init' s t Hf Hinit Hs.
  subst.
  reflexivity.
Qed.

End FoldableFacts.
End CoqLoad_664923f5a2dd.
