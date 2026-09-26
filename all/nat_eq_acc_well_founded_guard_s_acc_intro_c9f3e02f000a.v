(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: guard_S_unfold_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c9f3e02f000a.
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
Lemma guard_S_unfold_custom :
  forall (A : Type) (R : A -> A -> Prop) (n : nat) (wfR : well_founded R) (x : A),
    @guard A R (S n) wfR x =
    @Acc_intro A R x (fun y _ => @guard A R n (@guard A R n wfR) y).
Proof.
  reflexivity.
Qed.

End CoqLoad_c9f3e02f000a.
