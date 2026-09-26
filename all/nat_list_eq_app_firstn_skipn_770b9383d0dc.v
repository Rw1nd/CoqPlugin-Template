(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_23_theories_Data_LazyList.v
   Target lemma: firstn_skipn_decomp
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_770b9383d0dc.
Require Import Coq.Lists.List.

Require Import Coq.Logic.FunctionalExtensionality.

Import ListNotations.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma firstn_skipn_decomp :
  forall A (n : nat) (xs : list A),
    firstn n xs ++ skipn n xs = xs.
Proof.
  intros A n xs.
  revert xs.
  induction n as [|n IH].
  - intros [|x xs]; reflexivity.
  - intros [|x xs].
    + reflexivity.
    + simpl. rewrite IH. reflexivity.
Qed.

End CoqLoad_770b9383d0dc.
