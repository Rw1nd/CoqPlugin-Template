(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decideP_right_of_not_P
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eab45c743997.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).


(* Extracted target lemma. *)
Lemma decideP_right_of_not_P (P : Prop) (D : Decidable P) :
  ~ P -> exists np : ~ P, @decideP P D = right np.
Proof.
  intro Hnp.
  destruct (@decideP P D) as [p | np].
  - exfalso.
    apply Hnp.
    exact p.
  - exists np.
    reflexivity.
Qed.

End CoqLoad_eab45c743997.
