(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_is_known_fold_left_set_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c0060ab65d87.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.

Lemma user_is_known_set_inv:
  forall ki id x,
    is_known (PTree.set id tt ki) x = true ->
    x = id \/ is_known ki x = true.
Proof.
  intros ki id x H.
  destruct (peq x id).
  - left; auto.
  - right.
    unfold is_known in *.
    rewrite PTree.gso in H; auto.
Qed.


(* Extracted target lemma. *)
Lemma user_is_known_fold_left_set_inv:
  forall l ki x,
    is_known
      (List.fold_left
         (fun (ki0 : known_idents) (id : ident) => PTree.set id tt ki0) l ki) x = true ->
    is_known ki x = true \/ In x l.
Proof.
  induction l as [|a l IH]; intros ki x H; simpl in *.
  - left; auto.
  - apply IH in H.
    destruct H as [H | H].
    + apply user_is_known_set_inv in H.
      destruct H as [H | H].
      * right. left. auto.
      * left. auto.
    + right. right. auto.
Qed.

End CoqLoad_c0060ab65d87.
