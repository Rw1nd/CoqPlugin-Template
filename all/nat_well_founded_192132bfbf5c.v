(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: guard_well_founded_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_192132bfbf5c.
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
Theorem guard_well_founded_custom :
  forall (A : Type) (R : A -> A -> Prop) (n : nat) (wfR : well_founded R),
    well_founded R.
Proof.
  intros A R n wfR.
  exact (@guard A R n wfR).
Qed.

End CoqLoad_192132bfbf5c.
