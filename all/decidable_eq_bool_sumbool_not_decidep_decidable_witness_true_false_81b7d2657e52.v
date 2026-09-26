(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decideP_branch_bool
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_81b7d2657e52.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).

Lemma decidable_complete_true (P : Prop) (D : Decidable P) :
  P -> @Decidable_witness P D = true.
Proof.
  intro Hp.
  destruct (@Decidable_spec P D) as [_ Hcomplete].
  apply Hcomplete.
  exact Hp.
Qed.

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
Lemma decideP_branch_bool (P : Prop) (D : Decidable P) :
  match @decideP P D with
  | left _ => true
  | right _ => false
  end = @Decidable_witness P D.
Proof.
  destruct (@decideP P D) as [p | np].
  - symmetry.
    apply (@decidable_complete_true P D).
    exact p.
  - symmetry.
    apply (@decidable_complete_false P D).
    exact np.
Qed.

End CoqLoad_81b7d2657e52.
