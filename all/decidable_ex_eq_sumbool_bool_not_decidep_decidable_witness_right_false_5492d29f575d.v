(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decideP_right_implies_witness_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5492d29f575d.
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

Lemma decideP_right_implies (P : Prop) (D : Decidable P) :
  (exists np : ~ P, @decideP P D = right np) -> ~ P.
Proof.
  intros [np _].
  exact np.
Qed.


(* Extracted target lemma. *)
Lemma decideP_right_implies_witness_false (P : Prop) (D : Decidable P) :
  (exists np : ~ P, @decideP P D = right np) -> @Decidable_witness P D = false.
Proof.
  intro Hright.
  apply (@decidable_complete_false P D).
  apply (@decideP_right_implies P D).
  exact Hright.
Qed.

End CoqLoad_5492d29f575d.
