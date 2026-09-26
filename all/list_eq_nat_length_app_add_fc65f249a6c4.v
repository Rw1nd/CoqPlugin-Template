(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_23_theories_Data_LazyList.v
   Target lemma: length_app_list
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fc65f249a6c4.
Require Import Coq.Lists.List.

Require Import Coq.Logic.FunctionalExtensionality.

Import ListNotations.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma length_app_list :
  forall A (xs ys : list A),
    length (xs ++ ys) = length xs + length ys.
Proof.
  intros A xs ys.
  induction xs as [|x xs IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

End CoqLoad_fc65f249a6c4.
