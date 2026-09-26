(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_73_theories_Structures_Foldable.v
   Target lemma: fold_mon_eq_all
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5652eb5b2c27.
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
Lemma fold_mon_eq_all :
  forall m (M N : Monoid m) (f g : A -> m) (s t : T),
    M = N ->
    f = g ->
    s = t ->
    @fold_mon Foldable_T m M f s =
    @fold_mon Foldable_T m N g t.
Proof.
  intros m M N f g s t HM Hf Hs.
  subst.
  reflexivity.
Qed.

End FoldableFacts.
End CoqLoad_5652eb5b2c27.
