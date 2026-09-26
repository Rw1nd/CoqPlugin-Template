(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decidable_complete_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_78fb23823b50.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).


(* Extracted target lemma. *)
Lemma decidable_complete_false (P : Prop) (D : Decidable P) :
  ~ P -> @Decidable_witness P D = false.
Proof.
  intro Hnp.
  destruct (@Decidable_witness P D) eqn:Hw.
  - exfalso.
    apply Hnp.
    apply (@Decidable_sound P D).
    exact Hw.
  - reflexivity.
Qed.

End CoqLoad_78fb23823b50.
