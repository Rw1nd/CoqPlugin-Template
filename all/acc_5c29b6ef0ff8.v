(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: acc_intro_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5c29b6ef0ff8.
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
Lemma acc_intro_custom :
  forall (A : Type) (R : A -> A -> Prop) (x : A),
    (forall y : A, R y x -> Acc R y) ->
    Acc R x.
Proof.
  intros A R x H.
  constructor.
  exact H.
Qed.

End CoqLoad_5c29b6ef0ff8.
