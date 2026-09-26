(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divls_mul_params_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_60dd5317286d.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divls_mul_params_eq:
  forall d,
    divls_mul_params d =
    match
      find_div_mul_params Int64.wordsize
        (Int64.half_modulus - Int64.half_modulus mod d - 1) d 64
    with
    | None => None
    | Some (p, m) =>
        let p := p - 64 in
        if
          zlt 0 d &&
          zlt (two_p (64 + p)) (m * d) &&
          zle (m * d) (two_p (64 + p) + two_p (p + 1)) &&
          zle 0 m &&
          zlt m Int64.modulus &&
          zle 0 p &&
          zlt p 64
        then Some (p, m)
        else None
    end.
Proof.
  reflexivity.
Qed.

End CoqLoad_60dd5317286d.
