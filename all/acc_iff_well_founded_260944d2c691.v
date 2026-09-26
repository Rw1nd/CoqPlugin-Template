(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_53_theories_Recur_GenRec.v
   Target lemma: well_founded_iff_accessible_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_260944d2c691.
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
Lemma well_founded_iff_accessible_custom :
  forall (A : Type) (R : A -> A -> Prop),
    well_founded R <-> forall x : A, Acc R x.
Proof.
  intros A R.
  split; intro H; exact H.
Qed.

End CoqLoad_260944d2c691.
