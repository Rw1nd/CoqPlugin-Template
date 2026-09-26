(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: acc_no_back_edge_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9b304d63680a.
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

End CoqLoad_9b304d63680a.
