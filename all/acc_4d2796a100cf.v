(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: acc_induction_prop_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4d2796a100cf.
Require Import Coq.Classes.RelationClasses.

Fixpoint guard (A : Type) (R : A -> A -> Prop) (n : nat) (wfR : well_founded R) :
  well_founded R :=
  match n with
  | 0 => wfR
  | S n' =>
      fun x =>
        @Acc_intro A R x (fun y _ => @guard A R n' (@guard A R n' wfR) y)
  end.


(* Extracted target lemma. *)
Theorem acc_induction_prop_custom :
  forall (A : Type) (R : A -> A -> Prop) (P : A -> Prop) (x : A),
    Acc R x ->
    (forall z : A, (forall y : A, R y z -> P y) -> P z) ->
    P x.
Proof.
  intros A R P x Hacc Hstep.
  induction Hacc as [x Hpred IH].
  apply Hstep.
  exact IH.
Qed.

End CoqLoad_4d2796a100cf.
