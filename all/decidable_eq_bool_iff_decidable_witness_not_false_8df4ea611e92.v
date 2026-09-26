(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decidable_spec_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8df4ea611e92.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).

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


(* Extracted target lemma. *)
Lemma decidable_spec_false_iff (P : Prop) (D : Decidable P) :
  @Decidable_witness P D = false <-> ~ P.
Proof.
  split.
  - apply (@Decidable_complete_alt P D).
  - apply (@decidable_complete_false P D).
Qed.

End CoqLoad_8df4ea611e92.
