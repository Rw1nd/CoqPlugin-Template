(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_31_theories_Recur_Measure.v
   Target lemma: mlt_accessible_from_measure
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_745c70b2b229.
From Coq.Classes Require Import RelationClasses.

From Coq.Arith Require Wf_nat.

Section WellFoundedComposeDef.

Context {T U : Type}.

Variable f : T -> U.

Variable R : U -> U -> Prop.

Variable well_founded_R : well_founded R.

Definition compose (a b : T) : Prop := R (f a) (f b).

Definition well_founded_compose : well_founded compose :=
  fun t =>
  @Fix _ R well_founded_R (fun x => forall y, f y = x -> Acc compose y)
    (fun x recur y pf =>
     @Acc_intro _ compose y
       (fun y' (pf' : R (f y') (f y)) =>
        recur _
          match pf in (_ = t0) return (R (f y') t0) with
          | eq_refl => pf'
          end _ eq_refl))
    (f t) t eq_refl.

End WellFoundedComposeDef.

Arguments compose {T U} f R a b.

Section ComposeProperties.

Context {T U : Type}.

Variable f : T -> U.

Variable R : U -> U -> Prop.

Lemma compose_accessible_eq :
  forall u x, f x = u -> Acc R u -> Acc (compose f R) x.
Proof.
  intros u x Hxu Hu.
  revert x Hxu.
  induction Hu as [u Hu IH].
  intros x Hxu.
  constructor.
  intros y Hy.
  eapply IH.
  - unfold compose in Hy.
    rewrite Hxu in Hy.
    exact Hy.
  - reflexivity.
Qed.

Lemma compose_accessible :
  forall x, Acc R (f x) -> Acc (compose f R) x.
Proof.
  intros x Hx.
  eapply compose_accessible_eq.
  - reflexivity.
  - exact Hx.
Qed.

End ComposeProperties.

Section WellFoundedComposeProperties.

Context {T U : Type}.

Variable f : T -> U.

Variable R : U -> U -> Prop.

Variable well_founded_R : well_founded R.

End WellFoundedComposeProperties.

Section MeasureLtDef.

Context {T : Type}.

Variable m : T -> nat.

Definition mlt : T -> T -> Prop := compose m lt.

Definition well_founded_mlt : well_founded mlt :=
  @well_founded_compose T nat m lt Wf_nat.lt_wf.

End MeasureLtDef.

Arguments mlt {T} m a b.

Section MeasureLtProperties.

Context {T : Type}.

Variable m : T -> nat.


(* Extracted target lemma. *)
Lemma mlt_accessible_from_measure :
  forall x : T, Acc lt (m x) -> Acc (mlt m) x.
Proof.
  intros x Hx.
  exact (@compose_accessible T nat m lt x Hx).
Qed.

End MeasureLtProperties.
End CoqLoad_745c70b2b229.
