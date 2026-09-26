(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: guard_induction_type_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7747d0d386e8.
Require Import Coq.Classes.RelationClasses.

Fixpoint guard (A : Type) (R : A -> A -> Prop) (n : nat) (wfR : well_founded R) :
  well_founded R :=
  match n with
  | 0 => wfR
  | S n' =>
      fun x =>
        @Acc_intro A R x (fun y _ => @guard A R n' (@guard A R n' wfR) y)
  end.

Theorem acc_induction_type_custom :
  forall (A : Type) (R : A -> A -> Prop) (P : A -> Type) (x : A),
    Acc R x ->
    (forall z : A, (forall y : A, R y z -> P y) -> P z) ->
    P x.
Proof.
  intros A R P x Hacc Hstep.
  induction Hacc as [x Hpred IH].
  apply Hstep.
  exact IH.
Qed.

Theorem well_founded_induction_type_custom :
  forall (A : Type) (R : A -> A -> Prop) (P : A -> Type),
    well_founded R ->
    (forall x : A, (forall y : A, R y x -> P y) -> P x) ->
    forall x : A, P x.
Proof.
  intros A R P Hwf Hstep x.
  apply (acc_induction_type_custom A R P x).
  - apply Hwf.
  - exact Hstep.
Qed.


(* Extracted target lemma. *)
Theorem guard_induction_type_custom :
  forall (A : Type) (R : A -> A -> Prop) (n : nat) (P : A -> Type),
    well_founded R ->
    (forall x : A, (forall y : A, R y x -> P y) -> P x) ->
    forall x : A, P x.
Proof.
  intros A R n P Hwf Hstep x.
  apply (well_founded_induction_type_custom A R P (@guard A R n Hwf) Hstep x).
Qed.

End CoqLoad_7747d0d386e8.
