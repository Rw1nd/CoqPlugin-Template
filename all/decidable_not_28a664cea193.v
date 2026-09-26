(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decidable_not_closed
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_28a664cea193.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).


(* Extracted target lemma. *)
Theorem decidable_not_closed (P : Prop) :
  Decidable P -> Decidable (~ P).
Proof.
  intro D.
  destruct (@decideP P D) as [p | np].
  - refine (@Build_Decidable (~ P) false _).
    split.
    + intro H.
      discriminate H.
    + intro Hnp.
      exfalso.
      apply Hnp.
      exact p.
  - refine (@Build_Decidable (~ P) true _).
    split.
    + intro H.
      exact np.
    + intro H.
      reflexivity.
Qed.

End CoqLoad_28a664cea193.
