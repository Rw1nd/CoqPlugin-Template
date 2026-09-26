(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_opt_set_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eb94df3d2931.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_opt_set_inv:
  forall e optid ty e',
    opt_set e optid ty = OK e' ->
    match optid with
    | None => e' = e
    | Some id => S.set e id ty = OK e'
    end.
Proof.
  intros e optid ty e' H.
  destruct optid.
  - simpl in *. exact H.
  - simpl in H. inversion H. reflexivity.
Qed.

End CoqLoad_eb94df3d2931.
