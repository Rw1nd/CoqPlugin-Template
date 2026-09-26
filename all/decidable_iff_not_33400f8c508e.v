(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decidable_not_not_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_33400f8c508e.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).

Theorem decidable_double_negation_elimination (P : Prop) (D : Decidable P) :
  ~~ P -> P.
Proof.
  intro Hnnp.
  destruct (@decideP P D) as [p | np].
  - exact p.
  - exfalso.
    apply Hnnp.
    exact np.
Qed.


(* Extracted target lemma. *)
Theorem decidable_not_not_iff (P : Prop) (D : Decidable P) :
  ~~ P <-> P.
Proof.
  split.
  - apply (@decidable_double_negation_elimination P D).
  - intros Hp Hnp.
    apply Hnp.
    exact Hp.
Qed.

End CoqLoad_33400f8c508e.
