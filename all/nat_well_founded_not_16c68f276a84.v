(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: guard_irrefl_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_16c68f276a84.
Require Import Coq.Classes.RelationClasses.

Fixpoint guard (A : Type) (R : A -> A -> Prop) (n : nat) (wfR : well_founded R) :
  well_founded R :=
  match n with
  | 0 => wfR
  | S n' =>
      fun x =>
        @Acc_intro A R x (fun y _ => @guard A R n' (@guard A R n' wfR) y)
  end.

Lemma acc_irrefl_custom :
  forall (A : Type) (R : A -> A -> Prop) (x : A),
    Acc R x ->
    ~ R x x.
Proof.
  intros A R x Hacc.
  induction Hacc as [x Hpred IH].
  intro Hxx.
  exact (IH x Hxx Hxx).
Qed.


(* Extracted target lemma. *)
Lemma guard_irrefl_custom :
  forall (A : Type) (R : A -> A -> Prop) (n : nat) (wfR : well_founded R) (x : A),
    ~ R x x.
Proof.
  intros A R n wfR x.
  apply (acc_irrefl_custom A R x).
  exact (@guard A R n wfR x).
Qed.

End CoqLoad_16c68f276a84.
