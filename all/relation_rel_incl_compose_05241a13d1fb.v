(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_43_theories_Relations_Compose.v
   Target lemma: compose_monotone_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_05241a13d1fb.
Require Import Coq.Init.Logic.

Definition relation (T : Type) := T -> T -> Prop.

Definition rel_incl {T : Type} (R1 R2 : relation T) : Prop :=
  forall x y, R1 x y -> R2 x y.

Definition rel_equiv {T : Type} (R1 R2 : relation T) : Prop :=
  forall x y, R1 x y <-> R2 x y.

Definition id_rel {T : Type} : relation T :=
  fun x y => x = y.

Definition empty_rel {T : Type} : relation T :=
  fun _ _ => False.

Definition union_rel {T : Type} (R1 R2 : relation T) : relation T :=
  fun x y => R1 x y \/ R2 x y.

Definition converse {T : Type} (R : relation T) : relation T :=
  fun x y => R y x.

Definition reflexive {T : Type} (R : relation T) : Prop :=
  forall x, R x x.

Definition transitive {T : Type} (R : relation T) : Prop :=
  forall x y z, R x y -> R y z -> R x z.

Definition symmetric {T : Type} (R : relation T) : Prop :=
  forall x y, R x y -> R y x.

Definition functional {T : Type} (R : relation T) : Prop :=
  forall x y z, R x y -> R x z -> y = z.

Definition backward_functional {T : Type} (R : relation T) : Prop :=
  forall x y z, R x z -> R y z -> x = y.

Definition total {T : Type} (R : relation T) : Prop :=
  forall x, exists y, R x y.

Definition domain {T : Type} (R : relation T) (x : T) : Prop :=
  exists y, R x y.

Definition range {T : Type} (R : relation T) (y : T) : Prop :=
  exists x, R x y.

Definition preserves {T : Type} (R : relation T) (P Q : T -> Prop) : Prop :=
  forall x y, P x -> R x y -> Q y.

Definition graph {T : Type} (f : T -> T) : relation T :=
  fun x y => y = f x.

Section ComposeDef.

Variable T : Type.

Variables R1 R2 : relation T.

Definition compose (x z : T) : Prop := exists y, R1 x y /\ R2 y z.

End ComposeDef.

Arguments compose {T} R1 R2 x z.

Arguments id_rel {T} x y.

Arguments empty_rel {T} x y.

Arguments union_rel {T} R1 R2 x y.

Arguments converse {T} R x y.

Arguments graph {T} f x y.

Theorem rel_incl_refl :
  forall (T : Type) (R : relation T),
    rel_incl R R.
Proof.
  intros T R x y H.
  exact H.
Qed.

Theorem compose_monotone :
  forall (T : Type) (R1 R1' R2 R2' : relation T),
    rel_incl R1 R1' ->
    rel_incl R2 R2' ->
    rel_incl (compose R1 R2) (compose R1' R2').
Proof.
  intros T R1 R1' R2 R2' H1 H2 x z H.
  destruct H as [y [Hxy Hyz]].
  exists y.
  split.
  - apply (H1 x y).
    exact Hxy.
  - apply (H2 y z).
    exact Hyz.
Qed.


(* Extracted target lemma. *)
Theorem compose_monotone_right :
  forall (T : Type) (R1 R2 R2' : relation T),
    rel_incl R2 R2' ->
    rel_incl (compose R1 R2) (compose R1 R2').
Proof.
  intros T R1 R2 R2' H.
  eapply compose_monotone.
  - apply rel_incl_refl.
  - exact H.
Qed.

End CoqLoad_05241a13d1fb.
