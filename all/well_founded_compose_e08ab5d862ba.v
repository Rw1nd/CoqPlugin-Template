(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_31_theories_Recur_Measure.v
   Target lemma: compose_induction
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e08ab5d862ba.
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

End ComposeProperties.

Section WellFoundedComposeProperties.

Context {T U : Type}.

Variable f : T -> U.

Variable R : U -> U -> Prop.

Variable well_founded_R : well_founded R.


(* Extracted target lemma. *)
Theorem compose_induction :
  forall P : T -> Prop,
    (forall x, (forall y, compose f R y x -> P y) -> P x) ->
    forall x, P x.
Proof.
  intros P Hstep x.
  assert (forall z, Acc (compose f R) z -> P z) as Hacc.
  {
    intros z Hz.
    induction Hz as [z Hz IH].
    apply Hstep.
    exact IH.
  }
  apply Hacc.
  exact (well_founded_compose f R well_founded_R x).
Qed.

End WellFoundedComposeProperties.
End CoqLoad_e08ab5d862ba.
