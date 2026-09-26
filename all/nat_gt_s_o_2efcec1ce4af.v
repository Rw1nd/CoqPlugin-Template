(* Source: extracted_lemmas-gpt/VFA/VFA_3_Decide.v
   Target lemma: greater23
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2efcec1ce4af.
From VFA Require Import Perm.

Require Import Coq.Lists.List Coq.Lists.ListDec Coq.Arith.PeanoNat Coq.Bool.Bool Coq.Sorting.Permutation Coq.micromega.Lia.

Import ListNotations.


(* Extracted target lemma. *)
Lemma greater23 : 3 > 2.
Proof. lia. Qed.

End CoqLoad_2efcec1ce4af.
