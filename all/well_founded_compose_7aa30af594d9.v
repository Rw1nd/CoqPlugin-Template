(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_31_theories_Recur_Measure.v
   Target lemma: well_founded_compose_is_well_founded
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7aa30af594d9.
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
Theorem well_founded_compose_is_well_founded :
  well_founded (compose f R).
Proof.
  exact (well_founded_compose f R well_founded_R).
Qed.

End WellFoundedComposeProperties.
End CoqLoad_7aa30af594d9.
