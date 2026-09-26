(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: acc_irrefl_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_374cba354162.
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

End CoqLoad_374cba354162.
