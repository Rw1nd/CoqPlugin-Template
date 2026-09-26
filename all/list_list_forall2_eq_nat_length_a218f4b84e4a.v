(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_list_forall2_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a218f4b84e4a.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_list_forall2_length:
  forall (A B: Type) (P: A -> B -> Prop) l1 l2,
    list_forall2 P l1 l2 ->
    List.length l1 = List.length l2.
Proof.
  intros A B P l1 l2 H.
  induction H; simpl; auto.
Qed.

End CoqLoad_a218f4b84e4a.
