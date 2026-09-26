(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_64_theories_Tactics_Reify.v
   Target lemma: reification_contextual_symmetric
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d5db64c07fcb.
Require Import Lists.List.

Parameter P Q : Type.

Parameter D : P -> Q.

Class ClassReify (v : Q) : Type := {
  reify : P;
  reify_sound : D reify = v
}.

Arguments reify {v} _.

Arguments reify_sound {v} _.

Definition HasRepresentation (v : Q) : Prop :=
  exists p : P, D p = v.

Definition ConstructiveRepresentation : Type :=
  forall v : Q, { p : P | D p = v }.

Definition ReificationSound : Prop :=
  forall (v : Q) (r : ClassReify v), D (reify r) = v.

Definition ReificationComplete : Type :=
  forall v : Q, ClassReify v.

Definition ReificationConsistent : Prop :=
  forall (v : Q) (r1 r2 : ClassReify v),
    D (reify r1) = D (reify r2).

Definition ReificationCoherent : Prop :=
  forall (v w : Q) (rv : ClassReify v) (rw : ClassReify w),
    D (reify rv) = D (reify rw) -> v = w.

Definition ReificationFaithful : Prop :=
  forall (v w : Q) (rv : ClassReify v) (rw : ClassReify w),
    reify rv = reify rw -> v = w.

Definition ReificationContextual : Prop :=
  forall (R : Type) (f : Q -> R) (v : Q) (r : ClassReify v),
    f (D (reify r)) = f v.

Definition ReificationContextual2 : Prop :=
  forall (R : Type) (f : Q -> Q -> R)
         (v w : Q) (rv : ClassReify v) (rw : ClassReify w),
    f (D (reify rv)) (D (reify rw)) = f v w.

Definition ReificationReflectsPredicates : Prop :=
  forall (Pred : Q -> Prop) (v : Q) (r : ClassReify v),
    Pred (D (reify r)) <-> Pred v.

Definition ReificationReflectsRelations : Prop :=
  forall (Rel : Q -> Q -> Prop) (v w : Q)
         (rv : ClassReify v) (rw : ClassReify w),
    Rel (D (reify rv)) (D (reify rw)) <-> Rel v w.

Definition ReificationRespectful : Type :=
  forall (v w : Q), v = w -> ClassReify v -> ClassReify w.

Theorem reification_contextual_theorem :
  ReificationContextual.
Proof.
  intros R f v r.
  rewrite (reify_sound r).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Theorem reification_contextual_symmetric :
  forall (R : Type) (f : Q -> R) (v : Q) (r : ClassReify v),
    f v = f (D (reify r)).
Proof.
  intros R f v r.
  symmetry.
  apply reification_contextual_theorem.
Qed.

End CoqLoad_d5db64c07fcb.
