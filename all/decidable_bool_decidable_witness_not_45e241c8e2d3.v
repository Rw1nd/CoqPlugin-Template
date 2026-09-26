(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decidable_if_witness
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_45e241c8e2d3.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).


(* Extracted target lemma. *)
Lemma decidable_if_witness (P : Prop) (D : Decidable P) :
  if @Decidable_witness P D then P else ~ P.
Proof.
  destruct (@Decidable_witness P D) eqn:Hw.
  - apply (@Decidable_sound P D).
    exact Hw.
  - apply (@Decidable_complete_alt P D).
    exact Hw.
Qed.

End CoqLoad_45e241c8e2d3.
