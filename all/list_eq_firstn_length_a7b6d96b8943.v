(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_23_theories_Data_LazyList.v
   Target lemma: firstn_length_self
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a7b6d96b8943.
Require Import Coq.Lists.List.

Require Import Coq.Logic.FunctionalExtensionality.

Import ListNotations.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma firstn_length_self :
  forall A (xs : list A),
    firstn (length xs) xs = xs.
Proof.
  intros A xs.
  induction xs as [|x xs IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

End CoqLoad_a7b6d96b8943.
