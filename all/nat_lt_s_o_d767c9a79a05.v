(* Source: extracted_lemmas-gpt/VFA/VFA_3_Decide.v
   Target lemma: less37
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d767c9a79a05.
From VFA Require Import Perm.

Require Import Coq.Lists.List Coq.Lists.ListDec Coq.Arith.PeanoNat Coq.Bool.Bool Coq.Sorting.Permutation Coq.micromega.Lia.

Import ListNotations.


(* Extracted target lemma. *)
Lemma less37 : 3 < 7.
Proof. lia. Qed.

End CoqLoad_d767c9a79a05.
