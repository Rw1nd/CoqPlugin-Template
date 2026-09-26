(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decidable_and_closed
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4d4bcaee9013.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).


(* Extracted target lemma. *)
Theorem decidable_and_closed (P Q : Prop) :
  Decidable P -> Decidable Q -> Decidable (P /\ Q).
Proof.
  intros Dp Dq.
  destruct (@decideP P Dp) as [p | np].
  - destruct (@decideP Q Dq) as [q | nq].
    + refine (@Build_Decidable (P /\ Q) true _).
      split.
      * intro H.
        split; assumption.
      * intro H.
        reflexivity.
    + refine (@Build_Decidable (P /\ Q) false _).
      split.
      * intro H.
        discriminate H.
      * intros [_ Hq].
        exfalso.
        apply nq.
        exact Hq.
  - refine (@Build_Decidable (P /\ Q) false _).
    split.
    + intro H.
      discriminate H.
    + intros [Hp _].
      exfalso.
      apply np.
      exact Hp.
Qed.

End CoqLoad_4d4bcaee9013.
