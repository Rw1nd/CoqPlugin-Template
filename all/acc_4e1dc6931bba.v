(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: acc_subrelation_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4e1dc6931bba.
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
Lemma acc_subrelation_custom :
  forall (A : Type) (R S : A -> A -> Prop) (x : A),
    Acc R x ->
    (forall a b : A, S a b -> R a b) ->
    Acc S x.
Proof.
  intros A R S x Hacc Hsub.
  induction Hacc as [x Hpred IH].
  constructor.
  intros y Hyx.
  apply IH.
  apply Hsub.
  exact Hyx.
Qed.

End CoqLoad_4e1dc6931bba.
