(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_31_theories_Recur_Measure.v
   Target lemma: compose_transitive
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eda58a3b4109.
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


(* Extracted target lemma. *)
Lemma compose_transitive :
  Transitive R -> Transitive (compose f R).
Proof.
  intros HR a b c Hab Hbc.
  unfold compose in *.
  eapply HR.
  - exact Hab.
  - exact Hbc.
Qed.

End ComposeProperties.
End CoqLoad_eda58a3b4109.
