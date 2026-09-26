(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divu_mul_params_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_770bfb453b30.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divu_mul_params_eq:
  forall d,
    divu_mul_params d =
    match
      find_div_mul_params Int.wordsize
        (Int.modulus - Int.modulus mod d - 1) d 32
    with
    | None => None
    | Some (p, m) =>
        let p := p - 32 in
        if
          zlt 0 d &&
          zle (two_p (32 + p)) (m * d) &&
          zle (m * d) (two_p (32 + p) + two_p p) &&
          zle 0 m &&
          zlt m Int.modulus &&
          zle 0 p &&
          zlt p 32
        then Some (p, m)
        else None
    end.
Proof.
  reflexivity.
Qed.

End CoqLoad_770bfb453b30.
