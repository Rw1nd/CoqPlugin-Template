(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: well_founded_no_two_cycle_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_568cb4f54caf.
Require Import Coq.Classes.RelationClasses.

Fixpoint guard (A : Type) (R : A -> A -> Prop) (n : nat) (wfR : well_founded R) :
  well_founded R :=
  match n with
  | 0 => wfR
  | S n' =>
      fun x =>
        @Acc_intro A R x (fun y _ => @guard A R n' (@guard A R n' wfR) y)
  end.

Lemma acc_no_back_edge_custom :
  forall (A : Type) (R : A -> A -> Prop) (x : A),
    Acc R x ->
    forall y : A, R y x -> ~ R x y.
Proof.
  intros A R x Hacc.
  induction Hacc as [x Hpred IH].
  intros y Hyx Hxy.
  exact ((IH y Hyx x Hxy) Hyx).
Qed.

Lemma well_founded_asymmetric_custom :
  forall (A : Type) (R : A -> A -> Prop),
    well_founded R ->
    forall x y : A, R x y -> ~ R y x.
Proof.
  intros A R Hwf x y Hxy.
  apply (acc_no_back_edge_custom A R y (Hwf y) x Hxy).
Qed.


(* Extracted target lemma. *)
Lemma well_founded_no_two_cycle_custom :
  forall (A : Type) (R : A -> A -> Prop),
    well_founded R ->
    forall x y : A, R x y -> R y x -> False.
Proof.
  intros A R Hwf x y Hxy Hyx.
  apply (well_founded_asymmetric_custom A R Hwf x y Hxy).
  exact Hyx.
Qed.

End CoqLoad_568cb4f54caf.
