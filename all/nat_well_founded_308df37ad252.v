(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: nested_guard_well_founded_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_308df37ad252.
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
Theorem nested_guard_well_founded_custom :
  forall (A : Type) (R : A -> A -> Prop) (m n : nat) (wfR : well_founded R),
    well_founded R.
Proof.
  intros A R m n wfR.
  exact (@guard A R m (@guard A R n wfR)).
Qed.

End CoqLoad_308df37ad252.
