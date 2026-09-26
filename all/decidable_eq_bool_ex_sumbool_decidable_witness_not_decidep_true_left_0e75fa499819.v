(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decideP_left_of_witness_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0e75fa499819.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).

Lemma decideP_left_of_P (P : Prop) (D : Decidable P) :
  P -> exists p : P, @decideP P D = left p.
Proof.
  intro Hp.
  destruct (@decideP P D) as [p | np].
  - exists p.
    reflexivity.
  - exfalso.
    apply np.
    exact Hp.
Qed.


(* Extracted target lemma. *)
Lemma decideP_left_of_witness_true (P : Prop) (D : Decidable P) :
  @Decidable_witness P D = true -> exists p : P, @decideP P D = left p.
Proof.
  intro Hw.
  apply (@decideP_left_of_P P D).
  apply (@Decidable_sound P D).
  exact Hw.
Qed.

End CoqLoad_0e75fa499819.
