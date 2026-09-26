(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: wf_predecessor_accessible_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f8ef5bcde273.
Require Import Coq.Classes.RelationClasses.

Fixpoint guard (A : Type) (R : A -> A -> Prop) (n : nat) (wfR : well_founded R) :
  well_founded R :=
  match n with
  | 0 => wfR
  | S n' =>
      fun x =>
        @Acc_intro A R x (fun y _ => @guard A R n' (@guard A R n' wfR) y)
  end.

Lemma acc_inv_custom :
  forall (A : Type) (R : A -> A -> Prop) (x y : A),
    Acc R x ->
    R y x ->
    Acc R y.
Proof.
  intros A R x y Hacc Hyx.
  destruct Hacc as [Hpred].
  apply Hpred.
  exact Hyx.
Qed.


(* Extracted target lemma. *)
Lemma wf_predecessor_accessible_custom :
  forall (A : Type) (R : A -> A -> Prop),
    well_founded R ->
    forall x y : A, R y x -> Acc R y.
Proof.
  intros A R Hwf x y Hyx.
  apply (acc_inv_custom A R x y).
  - apply Hwf.
  - exact Hyx.
Qed.

End CoqLoad_f8ef5bcde273.
