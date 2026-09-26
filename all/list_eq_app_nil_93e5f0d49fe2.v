(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_23_theories_Data_LazyList.v
   Target lemma: app_nil_r_list
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_93e5f0d49fe2.
Require Import Coq.Lists.List.

Require Import Coq.Logic.FunctionalExtensionality.

Import ListNotations.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma app_nil_r_list :
  forall A (xs : list A),
    xs ++ [] = xs.
Proof.
  intros A xs.
  induction xs as [|x xs IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

End CoqLoad_93e5f0d49fe2.
