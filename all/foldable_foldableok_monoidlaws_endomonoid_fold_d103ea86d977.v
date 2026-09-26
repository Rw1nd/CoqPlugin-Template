(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_73_theories_Structures_Foldable.v
   Target lemma: fold_induction
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d103ea86d977.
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


(* Extracted target lemma. *)
Lemma fold_induction :
  forall (R : Type) (ML : MonoidLaws (EndoMonoid R))
         (P : R -> Prop) (f : A -> R -> R) (init : R) (u : T),
    P init ->
    (forall x y z,
       Add x y z ->
       P (fold R f init y) ->
       P (f x (fold R f init z))) ->
    P (fold R f init u).
Proof.
  intros R ML P f init u Hbase Hstep.
  eapply (FoldableOk_T.(fold_ind) (R -> R) (EndoMonoid R) ML (fun g => P (g init)) f u).
  - exact Hbase.
  - intros x y z Hxyz Hy.
    simpl.
    apply (Hstep x y z); [exact Hxyz | exact Hy].
Qed.

End FoldableFacts.
End CoqLoad_d103ea86d977.
