(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_23_theories_Data_LazyList.v
   Target lemma: In_app_list
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ded2ca296b6f.
Require Import Coq.Lists.List.

Require Import Coq.Logic.FunctionalExtensionality.

Import ListNotations.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma In_app_list :
  forall A (x : A) (xs ys : list A),
    In x (xs ++ ys) <-> In x xs \/ In x ys.
Proof.
  intros A x xs.
  induction xs as [|a xs IH].
  - intro ys. simpl. split.
    + intro H. right. exact H.
    + intro H. destruct H as [H | H].
      * inversion H.
      * exact H.
  - intro ys. simpl. split.
    + intro H. destruct H as [H | H].
      * left. left. exact H.
      * apply IH in H. destruct H as [H | H].
        -- left. right. exact H.
        -- right. exact H.
    + intro H. destruct H as [[H | H] | H].
      * left. exact H.
      * right. apply IH. left. exact H.
      * right. apply IH. right. exact H.
Qed.

End CoqLoad_ded2ca296b6f.
