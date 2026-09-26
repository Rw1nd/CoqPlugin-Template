(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divs_mul_params_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_863be4ea5f9e.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divs_mul_params_eq:
  forall d,
    divs_mul_params d =
    match
      find_div_mul_params Int.wordsize
        (Int.half_modulus - Int.half_modulus mod d - 1) d 32
    with
    | None => None
    | Some (p, m) =>
        let p := p - 32 in
        if
          zlt 0 d &&
          zlt (two_p (32 + p)) (m * d) &&
          zle (m * d) (two_p (32 + p) + two_p (p + 1)) &&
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

End CoqLoad_863be4ea5f9e.
