(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_73_theories_Structures_Foldable.v
   Target lemma: toList_induction_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2fcde153e57d.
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

Context {FoldableOk_T : FoldableOk}.

Lemma toList_induction_app :
  forall (ML : MonoidLaws ListMonoid)
         (P : list A -> Prop) (u : T),
    P (@nil A) ->
    (forall x y z,
       Add x y z ->
       P (toList y) ->
       P (List.app (x :: nil) (toList z))) ->
    P (toList u).
Proof.
  intros ML P u Hbase Hstep.
  eapply (FoldableOk_T.(fold_ind) (list A) ListMonoid ML P (fun x => x :: nil) u).
  - exact Hbase.
  - intros x y z Hxyz Hy.
    apply (Hstep x y z); [exact Hxyz | exact Hy].
Qed.


(* Extracted target lemma. *)
Lemma toList_induction_cons :
  forall (ML : MonoidLaws ListMonoid)
         (P : list A -> Prop) (u : T),
    P (@nil A) ->
    (forall x y z,
       Add x y z ->
       P (toList y) ->
       P (x :: toList z)) ->
    P (toList u).
Proof.
  intros ML P u Hbase Hstep.
  eapply (toList_induction_app ML P u).
  - exact Hbase.
  - intros x y z Hxyz Hy.
    change (P (x :: toList z)).
    apply (Hstep x y z); [exact Hxyz | exact Hy].
Qed.

End FoldableFacts.
End CoqLoad_2fcde153e57d.
