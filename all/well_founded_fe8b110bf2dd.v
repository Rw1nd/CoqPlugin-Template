(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: well_founded_subrelation_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fe8b110bf2dd.
Require Import Coq.Classes.RelationClasses.

Fixpoint guard (A : Type) (R : A -> A -> Prop) (n : nat) (wfR : well_founded R) :
  well_founded R :=
  match n with
  | 0 => wfR
  | S n' =>
      fun x =>
        @Acc_intro A R x (fun y _ => @guard A R n' (@guard A R n' wfR) y)
  end.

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


(* Extracted target lemma. *)
Lemma well_founded_subrelation_custom :
  forall (A : Type) (R S : A -> A -> Prop),
    well_founded R ->
    (forall a b : A, S a b -> R a b) ->
    well_founded S.
Proof.
  intros A R S Hwf Hsub x.
  apply (acc_subrelation_custom A R S x).
  - apply Hwf.
  - exact Hsub.
Qed.

End CoqLoad_fe8b110bf2dd.
