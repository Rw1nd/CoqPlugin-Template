(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_map_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0033f1c8a355.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_map_length:
  forall (A B: Type) (f: A -> B) (l: list A),
    List.length (List.map f l) = List.length l.
Proof.
  induction l; simpl; auto.
Qed.

End CoqLoad_0033f1c8a355.
