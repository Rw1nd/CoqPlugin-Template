(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_31_theories_Recur_Measure.v
   Target lemma: nat_le_succ_diag_r
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b6d61a4401fd.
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
(* Helpers for nat's `<=` relation, written without relying on
   `Nat.le_trans`/`Nat.le_succ_diag_r` names, which may not exist in
   the current Coq environment/import set. *)
Lemma nat_le_succ_diag_r :
  forall n : nat, n <= S n.
Proof.
  intro n.
  apply le_S.
  apply le_n.
Qed.

End MeasureLtProperties.
End CoqLoad_b6d61a4401fd.
