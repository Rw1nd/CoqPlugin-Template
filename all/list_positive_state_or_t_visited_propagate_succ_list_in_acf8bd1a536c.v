(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: propagate_succ_list_visited_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_acf8bd1a536c.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.

Lemma propagate_succ_visited_cases :
  forall s out n p,
    (propagate_succ s out n).(visited) p ->
    p = n \/ s.(visited) p.
Proof.
  intros s out n p H.
  unfold propagate_succ in H.
  destruct ((s.(aval)) ! n) as [oldl|] eqn:Hget; simpl in *.
  - destruct (L.beq oldl (L.lub oldl out)); simpl in *.
    + auto.
    + tauto.
  - tauto.
Qed.


(* Extracted target lemma. *)
Lemma propagate_succ_list_visited_cases :
  forall succs s out p,
    (propagate_succ_list s out succs).(visited) p ->
    s.(visited) p \/ List.In p succs.
Proof.
  induction succs as [|n rem IH]; intros s out p H.
  - simpl in H; auto.
  - simpl in H.
    specialize (IH (propagate_succ s out n) out p H).
    destruct IH as [IH | IH].
    + destruct (propagate_succ_visited_cases s out n p IH) as [Heq | Hvis].
      * right; subst; left; reflexivity.
      * left; exact Hvis.
    + right; right; exact IH.
Qed.

End CoqLoad_acf8bd1a536c.
