(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: rhs_valid_load_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_359320ce621a.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma rhs_valid_load_inv :
  forall valu ge sp chunk addr vl p,
  rhs_valid valu ge (Vptr sp Ptrofs.zero) (Load chunk addr vl p) ->
  exists b ofs bc,
    eval_addressing ge (Vptr sp Ptrofs.zero) addr (map valu vl) =
      Some (Vptr b ofs) /\
    pmatch bc b ofs p /\
    genv_match bc ge /\
    bc sp = BCstack.
Proof.
  intros valu ge sp chunk addr vl p H.
  inversion H as [| sp0 chunk0 addr0 vl0 p0 b ofs bc Haddr Hpm Hgenv Hbc |];
    subst.
  exists b, ofs, bc.
  split; [exact Haddr |
  split; [exact Hpm |
  split; [exact Hgenv |
  exact Hbc]]].
Qed.

End CoqLoad_359320ce621a.
