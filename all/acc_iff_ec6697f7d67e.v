(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: acc_iff_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ec6697f7d67e.
Require Import Coq.Classes.RelationClasses.

Fixpoint guard (A : Type) (R : A -> A -> Prop) (n : nat) (wfR : well_founded R) :
  well_founded R :=
  match n with
  | 0 => wfR
  | S n' =>
      fun x =>
        @Acc_intro A R x (fun y _ => @guard A R n' (@guard A R n' wfR) y)
  end.

Lemma acc_intro_custom :
  forall (A : Type) (R : A -> A -> Prop) (x : A),
    (forall y : A, R y x -> Acc R y) ->
    Acc R x.
Proof.
  intros A R x H.
  constructor.
  exact H.
Qed.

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


(* Extracted target lemma. *)
Lemma acc_iff_custom :
  forall (A : Type) (R : A -> A -> Prop) (x : A),
    Acc R x <-> (forall y : A, R y x -> Acc R y).
Proof.
  intros A R x.
  split.
  - apply acc_unfold_custom.
  - apply acc_intro_custom.
Qed.

End CoqLoad_ec6697f7d67e.
