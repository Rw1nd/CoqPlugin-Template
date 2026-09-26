(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decidable_sound_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7dd81cff992e.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).


(* Extracted target lemma. *)
Lemma decidable_sound_false (P : Prop) (D : Decidable P) :
  @Decidable_witness P D = false -> ~ P.
Proof.
  exact (@Decidable_complete_alt P D).
Qed.

End CoqLoad_7dd81cff992e.
