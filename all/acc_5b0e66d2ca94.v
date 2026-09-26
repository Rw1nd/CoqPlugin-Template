(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: acc_unfold_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5b0e66d2ca94.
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
Lemma acc_unfold_custom :
  forall (A : Type) (R : A -> A -> Prop) (x : A),
    Acc R x ->
    forall y : A, R y x -> Acc R y.
Proof.
  intros A R x Hacc y Hyx.
  destruct Hacc as [Hpred].
  apply Hpred.
  exact Hyx.
Qed.

End CoqLoad_5b0e66d2ca94.
