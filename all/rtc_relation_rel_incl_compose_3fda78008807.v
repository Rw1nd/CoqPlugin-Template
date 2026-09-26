(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_43_theories_Relations_Compose.v
   Target lemma: compose_rtc_closed
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3fda78008807.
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

Inductive rtc {T : Type} (R : relation T) : relation T :=
| rtc_refl : forall x, rtc R x x
| rtc_step : forall x y z, R x y -> rtc R y z -> rtc R x z.

Arguments rtc {T} R x y.

Arguments rtc_refl {T R} x.

Arguments rtc_step {T R} x y z _ _.

Theorem rtc_trans :
  forall (T : Type) (R : relation T),
    transitive (rtc R).
Proof.
  intros T R x y z Hxy Hyz.
  revert z Hyz.
  induction Hxy as [x | x y u Hxy Hyu IH].
  - intros z Hyz.
    exact Hyz.
  - intros z Huz.
    eapply rtc_step.
    + exact Hxy.
    + apply IH.
      exact Huz.
Qed.


(* Extracted target lemma. *)
Theorem compose_rtc_closed :
  forall (T : Type) (R : relation T),
    rel_incl (compose (rtc R) (rtc R)) (rtc R).
Proof.
  intros T R x z H.
  destruct H as [y [Hxy Hyz]].
  eapply rtc_trans.
  - exact Hxy.
  - exact Hyz.
Qed.

End CoqLoad_3fda78008807.
