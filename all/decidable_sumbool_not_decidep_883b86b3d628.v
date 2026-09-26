(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decideP_specification
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_883b86b3d628.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).


(* Extracted target lemma. *)
Theorem decideP_specification (P : Prop) (D : Decidable P) :
  match @decideP P D with
  | left _ => P
  | right _ => ~ P
  end.
Proof.
  destruct (@decideP P D) as [p | np].
  - exact p.
  - exact np.
Qed.

End CoqLoad_883b86b3d628.
